"""
PIFE TOPH

"""

import copy
import random
import secrets
import time
from functools import lru_cache
from itertools import combinations


# ============================================================
# CONFIGURAÇÃO
# ============================================================

VERSAO = "3.2.2"
NAIPES = ("Copas", "Ouros", "Espadas", "Paus")
NOMES = ("Você", "CPU 1", "CPU 2", "CPU 3")
NOMES_SIMULACAO = ("CPU 1", "CPU 2", "CPU 3", "CPU 4")

CARTAS_POR_JOGADOR = 9
MAX_TURNOS = 500
MAX_SIMULACOES = 5000
MAX_TEMPO_SIMULACAO = 30.0
MAX_TAMANHO_ENTRADA = 32

_rng_padrao = secrets.SystemRandom()


# ============================================================
# EXCEÇÕES
# ============================================================

class FimDePartida(Exception):
    """Indica que não há mais compra possível sem quebrar as regras."""


# ============================================================
# ENTRADA
# ============================================================

def ler_entrada(mensagem, limite=MAX_TAMANHO_ENTRADA):
    """Lê entradas curtas. Ctrl+C é propagado para permitir rollback."""
    try:
        resposta = input(mensagem)
    except (EOFError, OSError):
        print("\nEntrada indisponível. Voltando ao menu.")
        return None

    if len(resposta) > limite:
        print(f"Entrada muito longa. Limite: {limite} caracteres.")
        return ""
    if any(ord(c) < 32 and c not in "\t" for c in resposta):
        print("A entrada contém caracteres inválidos.")
        return ""
    return resposta.strip()


def ler_inteiro(mensagem, minimo, maximo, padrao=None):
    while True:
        resposta = ler_entrada(mensagem)
        if resposta is None:
            return None
        if resposta == "" and padrao is not None:
            return padrao
        if resposta.isdecimal():
            valor = int(resposta)
            if minimo <= valor <= maximo:
                return valor
        print(f"Digite um inteiro entre {minimo} e {maximo}.")


# ============================================================
# CARTAS E BARALHO
# ============================================================

def criar_baralho():
    return [(valor, naipe) for naipe in NAIPES for valor in range(1, 14)]


BARALHO = tuple(criar_baralho())
INDICE_CARTA = {carta: indice for indice, carta in enumerate(BARALHO)}


def carta_valida(carta):
    return (
        isinstance(carta, tuple)
        and len(carta) == 2
        and type(carta[0]) is int
        and 1 <= carta[0] <= 13
        and carta[1] in NAIPES
    )


def validar_baralho_completo(cartas):
    if not isinstance(cartas, (list, tuple)) or len(cartas) != 52:
        raise RuntimeError("O baralho precisa conter exatamente 52 cartas.")
    if any(not carta_valida(carta) for carta in cartas):
        raise RuntimeError("O baralho contém carta inválida.")
    if len(set(cartas)) != 52 or set(cartas) != set(BARALHO):
        raise RuntimeError("O baralho contém duplicações ou cartas faltando.")
    return True


def nome_carta(carta):
    valor, naipe = carta
    nomes = {1: "Ás", 11: "Valete", 12: "Dama", 13: "Rei"}
    return f"{nomes.get(valor, str(valor))} de {naipe}"


def mostrar_mao(mao):
    for indice, carta in enumerate(mao, 1):
        print(f"{indice:2}. {nome_carta(carta)}")


# ============================================================
# REGRAS E COMBINAÇÕES
# ============================================================

SEQUENCIAS = tuple(
    frozenset((inicio, inicio + 1, inicio + 2))
    for inicio in range(1, 12)
) + (frozenset((12, 13, 1)),)


def eh_jogo(trio):
    if len(trio) != 3 or len(set(trio)) != 3:
        return False

    valores = [c[0] for c in trio]
    naipes = [c[1] for c in trio]

    if len(set(valores)) == 1:
        return len(set(naipes)) == 3

    return len(set(naipes)) == 1 and frozenset(valores) in SEQUENCIAS


def _construir_mascaras_jogos():
    mascaras = []
    for trio in combinations(BARALHO, 3):
        if eh_jogo(trio):
            mascara = 0
            for carta in trio:
                mascara |= 1 << INDICE_CARTA[carta]
            mascaras.append(mascara)

    por_carta = [[] for _ in range(52)]
    for mascara in mascaras:
        for indice in range(52):
            if mascara & (1 << indice):
                por_carta[indice].append(mascara)

    return tuple(mascaras), tuple(tuple(x) for x in por_carta)


MASCARAS_JOGOS, JOGOS_POR_CARTA = _construir_mascaras_jogos()


@lru_cache(maxsize=250_000)
def _avaliar_mascara(mascara):
    """Maior número de cartas agrupáveis em jogos, sem sobreposição."""
    if mascara == 0:
        return 0

    bit = mascara & -mascara
    indice = bit.bit_length() - 1

    # Opção 1: deixar esta carta fora de um jogo.
    melhor = _avaliar_mascara(mascara ^ bit)

    # Opção 2: formar um jogo que contenha a primeira carta disponível.
    for jogo in JOGOS_POR_CARTA[indice]:
        if mascara & jogo == jogo:
            melhor = max(melhor, 3 + _avaliar_mascara(mascara ^ jogo))

    return melhor


def avaliar_mao(mao):
    if len(mao) != len(set(mao)):
        raise ValueError("A mão contém cartas duplicadas.")
    if any(not carta_valida(carta) for carta in mao):
        raise ValueError("A mão contém carta inválida.")
    mascara = 0
    for carta in mao:
        mascara |= 1 << INDICE_CARTA[carta]
    return _avaliar_mascara(mascara)


def jogos_possiveis(mao):
    return [
        tuple(trio)
        for trio in combinations(mao, 3)
        if eh_jogo(trio)
    ]


# ============================================================
# MEMÓRIA DAS CPUs
# ============================================================

class MemoriaCPU:
    def __init__(self):
        # vistas: cartas que a CPU sabe que saíram do monte nesta rodada.
        # descartes: cartas que estão atualmente na pilha pública.
        self.vistas = set()
        self.descartes = []
        # Cartas retiradas do descarte e cuja posse ainda é conhecida.
        self.compras_conhecidas = {i: set() for i in range(4)}

    def observar(self, carta):
        if not carta_valida(carta):
            raise ValueError("A memória recebeu uma carta inválida.")
        for cartas in self.compras_conhecidas.values():
            cartas.discard(carta)
        self.vistas.add(carta)
        if carta not in self.descartes:
            self.descartes.append(carta)

    def retirar_do_descarte(self, carta, jogador):
        if not carta_valida(carta) or jogador not in range(4):
            raise ValueError("Compra do descarte inválida.")
        self.descartes = [c for c in self.descartes if c != carta]
        self.vistas.add(carta)
        self.compras_conhecidas[jogador].add(carta)

    def reciclar(self, cartas):
        recicladas = set(cartas)
        self.vistas.difference_update(recicladas)
        self.descartes = [c for c in self.descartes if c not in recicladas]
        for conhecidas in self.compras_conhecidas.values():
            conhecidas.difference_update(recicladas)

    def cartas_desconhecidas(self, mao):
        return set(BARALHO) - self.vistas - set(mao)

    def probabilidade(self, alvos, mao):
        desconhecidas = self.cartas_desconhecidas(mao)
        if not desconhecidas:
            return 0.0
        return len(desconhecidas.intersection(alvos)) / len(desconhecidas)


def criar_memorias(descarte):
    memorias = [MemoriaCPU() for _ in range(4)]
    for memoria in memorias:
        for carta in descarte:
            memoria.observar(carta)
    return memorias


def registrar_compra_do_descarte(carta, jogador, memorias):
    for memoria in memorias:
        memoria.retirar_do_descarte(carta, jogador)


# ============================================================
# INTELIGÊNCIA ARTIFICIAL
# ============================================================

def cartas_que_completam(carta1, carta2):
    v1, n1 = carta1
    v2, n2 = carta2
    resultados = set()

    if carta1 == carta2:
        return resultados

    if v1 == v2:
        for naipe in NAIPES:
            candidata = (v1, naipe)
            if candidata not in (carta1, carta2):
                resultados.add(candidata)

    if n1 == n2:
        for sequencia in SEQUENCIAS:
            if v1 in sequencia and v2 in sequencia:
                for valor in sequencia.difference((v1, v2)):
                    resultados.add((valor, n1))

    return resultados


def potencial_mao(mao, memoria):
    potencial = 0.0
    for carta1, carta2 in combinations(mao, 2):
        alvos = cartas_que_completam(carta1, carta2)
        if alvos:
            potencial += memoria.probabilidade(alvos, mao)
    return potencial


def pontuacao_mao(mao, memoria):
    # Jogos concluídos têm prioridade; potencial desempata mãos equivalentes.
    jogos = avaliar_mao(mao)
    potencial = potencial_mao(mao, memoria)
    return jogos * 100.0 + potencial


def risco_descarte(carta, memorias, jogador):
    """
    Penaliza levemente cartas que podem completar pares conhecidos nas mãos
    adversárias. A memória só contém compras públicas ainda não descartadas.
    """
    risco = 0.0
    for adversario in range(4):
        if adversario == jogador:
            continue
        conhecidas = memorias[jogador].compras_conhecidas[adversario]
        for conhecida in conhecidas:
            if conhecida[1] == carta[1] and frozenset(
                (conhecida[0], carta[0])
            ) in {frozenset((a, b)) for seq in SEQUENCIAS
                  for a, b in combinations(seq, 2)}:
                risco += 0.15
            if conhecida[0] == carta[0]:
                risco += 0.15
    return risco


def melhor_descarte(mao, memoria, jogador=None, memorias=None):
    if not mao:
        raise ValueError("Não há cartas para descartar.")

    melhor_carta = None
    melhor_pontuacao = float("-inf")

    for carta in mao:
        teste = mao.copy()
        teste.remove(carta)
        pontuacao = pontuacao_mao(teste, memoria)

        if jogador is not None and memorias is not None:
            pontuacao -= risco_descarte(carta, memorias, jogador)

        if pontuacao > melhor_pontuacao:
            melhor_pontuacao = pontuacao
            melhor_carta = carta

    return melhor_carta


def decidir_compra(mao, descarte, memoria):
    if descarte is None:
        return False

    atual = pontuacao_mao(mao, memoria)
    mao_com_descarte = mao + [descarte]
    melhor = max(
        pontuacao_mao(mao_com_descarte[:i] + mao_com_descarte[i + 1:], memoria)
        for i in range(len(mao_com_descarte))
    )
    return melhor > atual + 0.001


# ============================================================
# DISTRIBUIÇÃO, INTEGRIDADE E RECICLAGEM
# ============================================================

def distribuir_cartas(rng_obj=None):
    rng_obj = rng_obj or _rng_padrao
    baralho = list(BARALHO)
    validar_baralho_completo(baralho)
    rng_obj.shuffle(baralho)

    maos = [
        [baralho.pop() for _ in range(CARTAS_POR_JOGADOR)]
        for _ in range(4)
    ]
    descarte = [baralho.pop()]
    return maos, baralho, descarte


def verificar_integridade(maos, monte, descarte, memorias=None):
    if not isinstance(maos, list) or len(maos) != 4:
        raise RuntimeError("Devem existir exatamente quatro mãos.")
    if not isinstance(monte, list) or not isinstance(descarte, list):
        raise RuntimeError("Monte ou descarte inválido.")

    todas = []
    for mao in maos:
        if not isinstance(mao, list):
            raise RuntimeError("Mão inválida.")
        if len(mao) not in (9, 10):
            raise RuntimeError("Mão com quantidade inválida de cartas.")
        todas.extend(mao)
    todas.extend(monte)
    todas.extend(descarte)

    if len(todas) != 52 or any(not carta_valida(c) for c in todas):
        raise RuntimeError("Quantidade ou tipo de carta inválido.")
    if len(set(todas)) != 52 or set(todas) != set(BARALHO):
        raise RuntimeError("Carta duplicada, faltando ou fora do baralho.")

    if memorias is not None:
        if len(memorias) != 4:
            raise RuntimeError("Quantidade incorreta de memórias.")
        descarte_atual = set(descarte)
        for memoria in memorias:
            if set(memoria.descartes) != descarte_atual:
                raise RuntimeError("Memória não corresponde ao descarte atual.")
            if not memoria.vistas.issubset(set(BARALHO)):
                raise RuntimeError("Memória contém carta desconhecida.")
            if set().union(*memoria.compras_conhecidas.values()) & descarte_atual:
                raise RuntimeError("Memória marca como oculta uma carta descartada.")
    return True


def reciclar_monte(monte, descarte, memorias, rng_obj=None):
    rng_obj = rng_obj or _rng_padrao
    if monte:
        return monte, descarte
    if len(descarte) <= 1:
        raise FimDePartida("Não há cartas suficientes para uma nova compra.")

    topo = descarte[-1]
    recicladas = descarte[:-1].copy()
    rng_obj.shuffle(recicladas)

    for memoria in memorias:
        memoria.reciclar(recicladas)

    return recicladas, [topo]


def verificar_vitoria(mao):
    return len(mao) == CARTAS_POR_JOGADOR and avaliar_mao(mao) == CARTAS_POR_JOGADOR


# ============================================================
# TURNOS
# ============================================================

def turno_cpu(jogador, maos, monte, descarte, memorias, rng_obj=None, mostrar=True):
    rng_obj = rng_obj or _rng_padrao
    mao = maos[jogador]
    nome_cpu = NOMES[jogador] if jogador < len(NOMES) else f"CPU {jogador + 1}"

    # A partida normal mostra cada ação; simulações rodam silenciosamente.
    if mostrar:
        print("\n" + "=" * 48, flush=True)
        print(f"INÍCIO DO TURNO: {nome_cpu.upper()}", flush=True)
        print("=" * 48, flush=True)

    if not monte:
        monte, descarte = reciclar_monte(monte, descarte, memorias, rng_obj)

    topo = descarte[-1] if descarte else None
    if topo is not None and decidir_compra(mao, topo, memorias[jogador]):
        carta = descarte.pop()
        registrar_compra_do_descarte(carta, jogador, memorias)
        mao.append(carta)
        origem_compra = "descarte"
    else:
        if not monte:
            monte, descarte = reciclar_monte(monte, descarte, memorias, rng_obj)
        if not monte:
            raise FimDePartida("Monte vazio.")
        carta = monte.pop()
        mao.append(carta)
        origem_compra = "monte"

    if mostrar:
        print(f"{nome_cpu} comprou do {origem_compra}.", flush=True)

    carta_jogada = melhor_descarte(mao, memorias[jogador], jogador, memorias)
    mao.remove(carta_jogada)
    descarte.append(carta_jogada)
    for memoria in memorias:
        memoria.observar(carta_jogada)

    if mostrar:
        print(f"{nome_cpu} descartou: {nome_carta(carta_jogada)}", flush=True)
        print(f"Cartas na mão: {len(mao)} | Cartas no monte: {len(monte)}", flush=True)
        print(f"FIM DO TURNO: {nome_cpu.upper()}", flush=True)
        print("=" * 48, flush=True)

    return monte, descarte


def turno_jogador(maos, monte, descarte, memorias, rng_obj=None):
    rng_obj = rng_obj or _rng_padrao
    mao = maos[0]

    print("\nSua mão:")
    mostrar_mao(mao)
    print("\nCarta no topo do descarte:")
    print(nome_carta(descarte[-1]))

    while True:
        escolha = ler_entrada("\nComprar do (1) Monte ou (2) Descarte? ")
        if escolha is None:
            raise EOFError("Entrada encerrada.")
        if escolha in ("1", "2"):
            if escolha == "2" and not descarte:
                print("O descarte está vazio.")
                continue
            if escolha == "1" and not monte:
                monte, descarte = reciclar_monte(
                    monte, descarte, memorias, rng_obj
                )
            if escolha == "1" and not monte:
                raise FimDePartida("Não há cartas para comprar.")
            break
        print("Escolha 1 ou 2.")

    if escolha == "2":
        carta = descarte.pop()
        registrar_compra_do_descarte(carta, 0, memorias)
        mao.append(carta)
    else:
        mao.append(monte.pop())

    print("\nSua mão atualizada:")
    mostrar_mao(mao)

    while True:
        resposta = ler_entrada("\nQual carta deseja descartar? ")
        if resposta is None:
            raise EOFError("Entrada encerrada.")
        if resposta.isdecimal():
            indice = int(resposta) - 1
            if 0 <= indice < len(mao):
                break
        print(f"Escolha um número entre 1 e {len(mao)}.")

    carta_jogada = mao.pop(indice)
    descarte.append(carta_jogada)
    for memoria in memorias:
        memoria.observar(carta_jogada)
    return monte, descarte


# ============================================================
# SIMULAÇÃO
# ============================================================

def simular_partida(rng_obj=None, limite_turnos=MAX_TURNOS):
    rng_obj = rng_obj or _rng_padrao
    maos, monte, descarte = distribuir_cartas(rng_obj)
    memorias = criar_memorias(descarte)
    jogador_atual = 0

    for turno in range(1, limite_turnos + 1):
        try:
            monte, descarte = turno_cpu(
                jogador_atual, maos, monte, descarte, memorias, rng_obj,
                mostrar=False,
            )
        except FimDePartida:
            return None, turno, "impasse"

        verificar_integridade(maos, monte, descarte, memorias)
        if verificar_vitoria(maos[jogador_atual]):
            return jogador_atual, turno, "vitória"

        jogador_atual = (jogador_atual + 1) % 4

    return None, limite_turnos, "limite"


def executar_testes(quantidade=1000, semente=None, limite_tempo=MAX_TEMPO_SIMULACAO):
    if type(quantidade) is not int or not 1 <= quantidade <= MAX_SIMULACOES:
        raise ValueError(f"Quantidade deve estar entre 1 e {MAX_SIMULACOES}.")
    if type(limite_tempo) not in (int, float) or not 1 <= limite_tempo <= 300:
        raise ValueError("O limite de tempo deve ficar entre 1 e 300 segundos.")

    rng_obj = random.Random(semente) if semente is not None else secrets.SystemRandom()
    vitorias = [0, 0, 0, 0]
    empates = 0
    impasses = 0
    erros = 0
    concluidas = 0
    turnos_totais = 0
    inicio = time.monotonic()
    prazo = inicio + limite_tempo
    intervalo = max(1, quantidade // 20)

    print(f"\nSimulando até {quantidade} partidas (limite: {limite_tempo:.0f}s)...")
    for partida in range(1, quantidade + 1):
        if time.monotonic() >= prazo:
            print("\nLimite de tempo atingido. Encerrando lote com segurança.")
            break
        try:
            vencedor, turnos, resultado = simular_partida(rng_obj)
            concluidas += 1
            turnos_totais += turnos
            if vencedor is not None:
                vitorias[vencedor] += 1
            else:
                empates += 1
                if resultado == "impasse":
                    impasses += 1
        except Exception as erro:
            erros += 1
            print(f"Falha na partida {partida}: {type(erro).__name__}: {erro}")

        if partida % intervalo == 0 or partida == quantidade:
            print(
                f"Partidas: {partida}/{quantidade} | "
                f"Concluídas: {concluidas} | Erros: {erros}"
            )

    duracao = time.monotonic() - inicio
    print("\n========== RESULTADO ==========")
    for i, total in enumerate(vitorias):
        print(f"{NOMES_SIMULACAO[i]}: {total} vitórias")
    print(f"Empates/limite de turnos: {empates}")
    print(f"Impasse de compra: {impasses}")
    print(f"Erros: {erros}")
    print(f"Partidas concluídas: {concluidas}/{quantidade}")
    if concluidas:
        print(f"Média de turnos: {turnos_totais / concluidas:.2f}")
    print(f"Tempo decorrido: {duracao:.2f}s")
    print("================================")


# ============================================================
# AUTOTESTES
# ============================================================

def executar_autotestes():
    testes = 0

    validar_baralho_completo(criar_baralho())
    testes += 1

    if eh_jogo([(1, "Copas"), (2, "Copas"), (3, "Copas")]):
        testes += 1
    else:
        raise AssertionError("Sequência simples não reconhecida.")

    if eh_jogo([(12, "Copas"), (13, "Copas"), (1, "Copas")]):
        testes += 1
    else:
        raise AssertionError("Sequência Rei-Ás não reconhecida.")

    if eh_jogo([(7, "Copas"), (7, "Ouros"), (7, "Espadas")]):
        testes += 1
    else:
        raise AssertionError("Trinca não reconhecida.")

    if avaliar_mao([(1, "Copas"), (2, "Copas"), (3, "Copas")]) != 3:
        raise AssertionError("Avaliação de mão incorreta.")
    testes += 1

    maos, monte, descarte = distribuir_cartas(random.Random(1234))
    memorias = criar_memorias(descarte)
    verificar_integridade(maos, monte, descarte, memorias)
    testes += 1

    vencedor, turnos, resultado = simular_partida(
        random.Random(4321), limite_turnos=MAX_TURNOS
    )
    if not (0 <= turnos <= MAX_TURNOS):
        raise AssertionError("Contagem de turnos inválida.")
    if resultado not in ("vitória", "impasse", "limite"):
        raise AssertionError("Resultado de simulação desconhecido.")
    testes += 1

    print(f"\nAutotestes concluídos: {testes}/{testes} aprovados.")
    print("Regras, avaliação, integridade e simulação básica verificadas.")


# ============================================================
# PARTIDA HUMANA COM ROLLBACK
# ============================================================

def iniciar_jogo():
    maos, monte, descarte = distribuir_cartas()
    memorias = criar_memorias(descarte)
    jogador_atual = 0
    turnos = 0
    verificar_integridade(maos, monte, descarte, memorias)

    while turnos < MAX_TURNOS:
        # Snapshot por turno: qualquer falha restaura cartas e memórias.
        estado = (
            copy.deepcopy(maos),
            monte.copy(),
            descarte.copy(),
            copy.deepcopy(memorias),
            jogador_atual,
            turnos,
        )
        try:
            if not monte:
                monte, descarte = reciclar_monte(monte, descarte, memorias)

            if jogador_atual == 0:
                print("\n" + "=" * 34)
                print("             SUA VEZ")
                print("=" * 34)
                monte, descarte = turno_jogador(
                    maos, monte, descarte, memorias
                )
            else:
                nome_cpu = NOMES[jogador_atual]
                print("\n" + "=" * 42)
                print(f"          TURNO DE {nome_cpu.upper()}")
                print("=" * 42)
                print(f"{nome_cpu} está analisando a mão e escolhendo uma compra...")

                monte, descarte = turno_cpu(
                    jogador_atual, maos, monte, descarte, memorias
                )

                carta_descartada = descarte[-1]
                print(f"\n{nome_cpu} terminou o turno.")
                print(f"Carta descartada: {nome_carta(carta_descartada)}")
                print(f"Cartas restantes na mão: {len(maos[jogador_atual])}")
                print(f"Cartas no monte: {len(monte)}")
                print("=" * 42)

            verificar_integridade(maos, monte, descarte, memorias)
            turnos += 1

            if verificar_vitoria(maos[jogador_atual]):
                print("\n" + "=" * 34)
                print(f"{NOMES[jogador_atual]} VENCEU!")
                print("=" * 34)
                return

            jogador_atual = (jogador_atual + 1) % 4

        except (KeyboardInterrupt, EOFError):
            maos, monte, descarte, memorias, jogador_atual, turnos = estado
            print("\nPartida interrompida. O turno foi revertido com segurança.")
            return
        except FimDePartida as erro:
            maos, monte, descarte, memorias, jogador_atual, turnos = estado
            print(f"\nPartida encerrada: {erro}")
            return
        except Exception:
            maos, monte, descarte, memorias, jogador_atual, turnos = estado
            raise

    print(f"\nPartida encerrada pelo limite de {MAX_TURNOS} turnos.")


# ============================================================
# MENU E INICIALIZAÇÃO
# ============================================================

def menu():
    while True:
        print(f"\n========== PIFE {VERSAO} ==========")
        print("1. Jogar contra 3 CPUs")
        print("2. Simular partidas automaticamente")
        print("3. Executar autotestes")
        print("4. Sair")
        print("=" * 32)

        escolha = ler_entrada("Escolha: ")
        if escolha is None or escolha == "4":
            print("Até mais!")
            return

        if escolha == "1":
            try:
                iniciar_jogo()
            except Exception as erro:
                print(f"\nErro durante a partida: {type(erro).__name__}: {erro}")

        elif escolha == "2":
            quantidade = ler_inteiro(
                f"Quantidade de partidas (1-{MAX_SIMULACOES}): ",
                1, MAX_SIMULACOES
            )
            if quantidade is None:
                return
            semente_txt = ler_entrada(
                "Semente para repetir o teste (Enter = aleatória): "
            )
            if semente_txt is None:
                return
            if semente_txt and (
                not semente_txt.isdecimal() or len(semente_txt) > 12
            ):
                print("Semente inválida. Use até 12 algarismos.")
                continue
            semente = int(semente_txt) if semente_txt else None
            try:
                executar_testes(quantidade, semente)
            except Exception as erro:
                print(f"\nErro na simulação: {type(erro).__name__}: {erro}")

        elif escolha == "3":
            try:
                executar_autotestes()
            except Exception as erro:
                print(f"\nAutoteste reprovado: {type(erro).__name__}: {erro}")

        else:
            print("Opção inválida.")


def main():
    try:
        menu()
    except KeyboardInterrupt:
        print("\nPrograma encerrado pelo usuário.")
    except Exception as erro:
        print(f"\nFalha inesperada: {type(erro).__name__}: {erro}")


if __name__ == "__main__":
    main()
