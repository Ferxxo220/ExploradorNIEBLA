"""
juego.py — Simulador único del proyecto final · Cómputo Evolutivo I (3er parcial)
Programación Genética ESTILO PROGRAMA: el árbol consulta sensores (sí/no) y ejecuta acciones.

Un solo archivo con los 10 juegos. Tu archivo de instancia (equipoXX.json) dice cuál es el tuyo.

    from juego import Juego, FinDePartida

    j = Juego("equipo07.json", semilla=3)
    j.SENSORES, j.ACCIONES          # nombres disponibles en TU juego
    j.sensor("peligro_adelante")    # -> True / False   (se calcula en el momento)
    j.accion("izq")                 # gasta un turno; lanza FinDePartida cuando termina la partida
    j.puntaje()                     # aptitud de esa partida

    j = Juego("equipo07.json", semilla=3, grabar=True)   # ... juegas una partida ...
    j.ver()                         # la reproduce en una ventana Tkinter (sin servidor)

Desde la terminal:
    python juego.py equipo07.json --info                         # reglas, sensores y acciones
    python juego.py equipo07.json --base codiciosa --semilla 3   # corre la codiciosa y la muestra
    python juego.py equipo07.json --base aleatoria --semilla 3 --sin-visor

Sensores propuestos por el equipo (se defienden en la presentación):
    j.agregar_sensor("cola_cerca", lambda j: ...)   # función que recibe el juego y devuelve True/False

Convenciones: coordenadas (x, y) con y hacia abajo. Direcciones N, E, S, O.
Orden de cada turno: 1) tu acción  2) el mundo se mueve  3) choques (incluidas las casillas que
recorre un objeto rápido)  4) puntaje.
"""
import json
import random
import sys
from collections import deque

DIRS = [(0, -1), (1, 0), (0, 1), (-1, 0)]          # N, E, S, O
NOMBRE_DIR = 'NESO'


class FinDePartida(Exception):
    """Se lanza al intentar actuar cuando la partida ya terminó."""


# ================================================================ utilidades de cuadrícula
def mover(p, d, k=1):
    return (p[0] + DIRS[d][0] * k, p[1] + DIRS[d][1] * k)


def manhattan(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def relleno(inicio, pasable, tope=10 ** 6):
    """Casillas alcanzables desde 'inicio' (incluida), hasta 'tope'."""
    if not pasable(inicio):
        return set()
    vistos, cola = {inicio}, deque([inicio])
    while cola and len(vistos) < tope:
        x, y = cola.popleft()
        for q in ((x, y - 1), (x + 1, y), (x, y + 1), (x - 1, y)):
            if q not in vistos and pasable(q):
                vistos.add(q)
                cola.append(q)
    return vistos


def relleno_libre(inicio, bloqueadas, tope=10 ** 6):
    """Igual que relleno(), pero lo bloqueado es un conjunto (más rápido)."""
    if inicio in bloqueadas:
        return set()
    vistos, cola = {inicio}, deque([inicio])
    while cola and len(vistos) < tope:
        x, y = cola.popleft()
        for q in ((x, y - 1), (x + 1, y), (x, y + 1), (x - 1, y)):
            if q not in vistos and q not in bloqueadas:
                vistos.add(q)
                cola.append(q)
    return vistos


def paso_hacia(origen, es_meta, pasable):
    """Primer paso (dirección) del camino más corto a la meta más cercana. None si no hay."""
    padre, cola = {origen: None}, deque([origen])
    while cola:
        p = cola.popleft()
        if p != origen and es_meta(p):
            meta = p
            while padre[p] != origen:
                p = padre[p]
            dx, dy = p[0] - origen[0], p[1] - origen[1]
            return DIRS.index((dx, dy)), meta
        for d in range(4):
            q = mover(p, d)
            if q not in padre and (pasable(q) or es_meta(q)):
                padre[q] = p
                cola.append(q)
    return None, None


def distancias(origen, pasable):
    dist, cola = {origen: 0}, deque([origen])
    while cola:
        p = cola.popleft()
        for d in range(4):
            q = mover(p, d)
            if q not in dist and pasable(q):
                dist[q] = dist[p] + 1
                cola.append(q)
    return dist


def laberinto(ancho, alto, rng, trenzado=0.0):
    """Laberinto perfecto en coordenadas impares (DFS); 'trenzado' quita callejones (crea ciclos)."""
    piso = set()
    inicio = (1, 1)
    piso.add(inicio)
    pila = [inicio]
    while pila:
        x, y = pila[-1]
        opciones = [(x + 2 * dx, y + 2 * dy, dx, dy) for dx, dy in DIRS
                    if 0 < x + 2 * dx < ancho - 1 and 0 < y + 2 * dy < alto - 1 and (x + 2 * dx, y + 2 * dy) not in piso]
        if not opciones:
            pila.pop()
            continue
        nx, ny, dx, dy = rng.choice(opciones)
        piso |= {(x + dx, y + dy), (nx, ny)}
        pila.append((nx, ny))
    if trenzado:
        for x in range(1, ancho - 1, 2):
            for y in range(1, alto - 1, 2):
                abiertos = [d for d in range(4) if mover((x, y), d) in piso]
                if len(abiertos) == 1 and rng.random() < trenzado:
                    cerrados = [d for d in range(4) if mover((x, y), d) not in piso
                                and 0 < x + 2 * DIRS[d][0] < ancho - 1 and 0 < y + 2 * DIRS[d][1] < alto - 1]
                    if cerrados:
                        piso.add(mover((x, y), rng.choice(cerrados)))
    return piso


# ================================================================ motor común
class Base:
    NOMBRE = ''
    DESCRIPCION = ''
    MAX_TURNOS = 500
    UMBRALES = {}
    PALETA = {}

    def __init__(self, cfg, semilla=0, grabar=False, max_turnos=None):
        self.cfg = cfg
        self.semilla = semilla
        self.rng = random.Random(f'{cfg.get("semilla_mapa", 0)}-{semilla}')
        self.U = dict(self.UMBRALES, **cfg.get('umbrales', {}))
        self.max_turnos = max_turnos or cfg.get('max_turnos', self.MAX_TURNOS)
        self.turno = 0
        self.terminado, self.motivo = False, ''
        self._cache, self._memo = {}, {}
        self._extra = {}
        self.SENSORES, self.ACCIONES = [], []
        self.iniciar()
        self.grabar = grabar
        self.cuadros = []
        if grabar:
            self._grabar('inicio')

    # --- API pública -------------------------------------------------------
    def sensor(self, nombre):
        if nombre in self._cache:
            return self._cache[nombre]
        if nombre in self._extra:
            v = bool(self._extra[nombre](self))
        elif nombre in self.SENSORES:
            v = bool(getattr(self, 's_' + nombre)())
        else:
            raise ValueError(f'sensor desconocido en {self.NOMBRE}: {nombre}')
        self._cache[nombre] = v
        return v

    def accion(self, nombre):
        if self.terminado:
            raise FinDePartida
        if nombre not in self.ACCIONES:
            raise ValueError(f'acción desconocida en {self.NOMBRE}: {nombre}')
        self.turno += 1
        self._cache, self._memo = {}, {}
        self.paso(nombre)
        if not self.terminado and self.turno >= self.max_turnos:
            self.terminado, self.motivo = True, 'tiempo'
        if self.grabar:
            self._grabar(nombre)
        if self.terminado:
            raise FinDePartida

    def puntaje(self):
        raise NotImplementedError

    def agregar_sensor(self, nombre, funcion):
        """Sensor propuesto por el equipo: funcion(juego) -> bool."""
        self._extra[nombre] = funcion
        if nombre not in self.SENSORES:
            self.SENSORES = list(self.SENSORES) + [nombre]

    # --- para las subclases ------------------------------------------------
    def iniciar(self):
        raise NotImplementedError

    def paso(self, accion):
        raise NotImplementedError

    def morir(self, motivo):
        self.terminado, self.motivo = True, motivo

    def dibujo(self):
        """Lista de cadenas, una por fila, con un carácter por casilla (para el visor)."""
        raise NotImplementedError

    def texto(self):
        return ''

    # --- visor -------------------------------------------------------------
    def _grabar(self, accion):
        self.cuadros.append(dict(filas=self.dibujo(), turno=self.turno, accion=accion,
                                 info=self.texto(), puntaje=round(self.puntaje(), 1),
                                 fin=self.motivo if self.terminado else ''))

    def ver(self, celda=None, ms=90):
        """Reproduce la partida grabada. Espacio = pausa · ↑/↓ = velocidad · ←/→ = cuadro a cuadro · r = reiniciar."""
        if not self.cuadros:
            raise RuntimeError('No hay partida grabada: crea el juego con grabar=True y juega antes de ver().')
        import tkinter as tk
        filas0 = self.cuadros[0]['filas']
        alto, ancho = len(filas0), len(filas0[0])
        celda = celda or max(10, min(30, 640 // max(alto, ancho)))
        raiz = tk.Tk()
        raiz.title(f'{self.NOMBRE} · semilla {self.semilla}')
        lienzo = tk.Canvas(raiz, width=ancho * celda, height=alto * celda + 40, bg='#101418', highlightthickness=0)
        lienzo.pack()
        est = dict(i=0, pausa=False, ms=ms)

        def dibujar():
            c = self.cuadros[est['i']]
            lienzo.delete('all')
            for y, fila in enumerate(c['filas']):
                for x, ch in enumerate(fila):
                    color = self.PALETA.get(ch)
                    if color:
                        lienzo.create_rectangle(x * celda, y * celda, (x + 1) * celda, (y + 1) * celda,
                                                fill=color, outline='#101418')
            t = f"turno {c['turno']}  ·  acción: {c['accion']}  ·  puntaje {c['puntaje']}  {c['info']}"
            if c['fin']:
                t += f"   ■ FIN: {c['fin']}"
            lienzo.create_text(8, alto * celda + 20, anchor='w', text=t, fill='#e6e6e6', font=('Consolas', 10))

        def avanzar():
            if not est['pausa'] and est['i'] < len(self.cuadros) - 1:
                est['i'] += 1
                dibujar()
            raiz.after(est['ms'], avanzar)

        def tecla(e):
            k = e.keysym
            if k == 'space':
                est['pausa'] = not est['pausa']
            elif k == 'Up':
                est['ms'] = max(10, est['ms'] - 20)
            elif k == 'Down':
                est['ms'] += 20
            elif k == 'Right':
                est['pausa'] = True; est['i'] = min(len(self.cuadros) - 1, est['i'] + 1); dibujar()
            elif k == 'Left':
                est['pausa'] = True; est['i'] = max(0, est['i'] - 1); dibujar()
            elif k.lower() == 'r':
                est['i'] = 0; dibujar()

        raiz.bind('<Key>', tecla)
        dibujar()
        raiz.after(500, avanzar)
        raiz.mainloop()

    # --- utilidades relativas a una dirección ------------------------------
    @staticmethod
    def girar(d, lado):
        return {'adelante': d, 'avanza': d, 'izq': (d + 3) % 4, 'der': (d + 1) % 4, 'atras': (d + 2) % 4}[lado]

    @staticmethod
    def hacia(origen, d, destino):
        """True si 'destino' está en el semiplano de la dirección d vista desde 'origen'."""
        return (destino[0] - origen[0]) * DIRS[d][0] + (destino[1] - origen[1]) * DIRS[d][1] > 0


# ================================================================ 1 · Pac-Man
_CACHE_LAB = {}


class PacMan(Base):
    NOMBRE = 'Pac-Man'
    DESCRIPCION = 'Come todas las píldoras sin que te atrapen. Con una píldora de poder, los fantasmas se ponen azules y puedes comértelos.'
    MAX_TURNOS = 400
    UMBRALES = dict(fantasma_cerca=5, fantasma_muy_cerca=2, azul_cerca=6, azul_por_acabar=5,
                    poder_cerca=6, pildora_vigilada=3)
    PALETA = {'#': '#2b3a8c', '.': '#e8d9a0', 'o': '#ffcf40', 'C': '#ffe600', 'G': '#ff4d6d',
              'g': '#4da3ff', ' ': '#101418', 'h': '#3a2a4a'}

    def iniciar(self):
        c = self.cfg
        self.W = self.H = c.get('tamano', 15)
        clave = (c.get('semilla_mapa', 0), self.W, c.get('trenzado', 0.5))
        if clave not in _CACHE_LAB:
            piso = laberinto(self.W, self.H, random.Random(clave[0]), clave[2])
            D = {p: distancias(p, piso.__contains__) for p in piso}
            _CACHE_LAB[clave] = (piso, D)
        self.piso, self.D = _CACHE_LAB[clave]
        m = self.W // 2
        self.casa = (m if m % 2 else m + 1, m if m % 2 else m + 1)
        self.pac = (self.casa[0], self.H - 2)
        self.pac_prev = self.pac
        esquinas = [(1, 1), (self.W - 2, 1), (1, self.H - 2), (self.W - 2, self.H - 2)]
        self.poder = set(esquinas) - {self.pac}
        self.pildoras = set(self.piso) - self.poder - {self.pac, self.casa}
        self.fantasmas = [dict(pos=self.casa, prev=self.casa, azul=False, casa=k * 6) for k in range(c.get('fantasmas', 2))]
        self.p_persigue = c.get('p_persecucion', 0.7)
        self.p_persigue2 = c.get('p_persecucion2', 0.0)
        self.vel = c.get('vel_fantasma', 0.85)
        self.dur_azul = c.get('duracion_azul', 20)
        self.azul_t = 0
        self.puntos = 0
        self.comidos = 0
        self.SENSORES = ['fantasma_cerca', 'fantasma_muy_cerca', 'hay_azules', 'azul_cerca', 'azul_por_acabar',
                         'poder_cerca', 'quedan_poder', 'pildora_vigilada', 'huida_cerrada']
        self.ACCIONES = ['ve_pildora', 've_poder', 'huye', 'caza']

    # utilidades
    def _activos(self, azul=None):
        return [f for f in self.fantasmas if f['casa'] == 0 and (azul is None or f['azul'] == azul)]

    def _d(self, a, b):
        return self.D[a].get(b, 999)

    def _paso_a(self, metas):
        if not metas:
            return None
        meta = min(metas, key=lambda t: self._d(self.pac, t))
        d0 = self._d(self.pac, meta)
        for d in range(4):
            q = mover(self.pac, d)
            if q in self.piso and self._d(q, meta) == d0 - 1:
                return q
        return None

    def _paso_huye(self):
        malos = [f['pos'] for f in self._activos(False)]
        if not malos:
            return None
        vecinas = [mover(self.pac, d) for d in range(4) if mover(self.pac, d) in self.piso]
        return max(vecinas, key=lambda q: min(self._d(q, g) for g in malos))

    def _dist_min(self, pos):
        return min((self._d(self.pac, p) for p in pos), default=999)

    # sensores
    def s_fantasma_cerca(self):
        return self._dist_min([f['pos'] for f in self._activos(False)]) <= self.U['fantasma_cerca']

    def s_fantasma_muy_cerca(self):
        return self._dist_min([f['pos'] for f in self._activos(False)]) <= self.U['fantasma_muy_cerca']

    def s_hay_azules(self):
        return bool(self._activos(True))

    def s_azul_cerca(self):
        return self._dist_min([f['pos'] for f in self._activos(True)]) <= self.U['azul_cerca']

    def s_azul_por_acabar(self):
        return 0 < self.azul_t <= self.U['azul_por_acabar']

    def s_poder_cerca(self):
        return self._dist_min(self.poder) <= self.U['poder_cerca']

    def s_quedan_poder(self):
        return bool(self.poder)

    def s_pildora_vigilada(self):
        objetivo = self.pildoras or self.poder
        if not objetivo:
            return False
        t = min(objetivo, key=lambda p: self._d(self.pac, p))
        return any(self._d(t, f['pos']) <= self.U['pildora_vigilada'] for f in self._activos(False))

    def s_huida_cerrada(self):
        q = self._paso_huye()
        if q is None:
            return False
        return sum(mover(q, d) in self.piso for d in range(4)) <= 1

    # dinámica
    def _choques(self):
        for f in self._activos():
            cruce = f['pos'] == self.pac_prev and f['prev'] == self.pac
            if f['pos'] == self.pac or cruce:
                if f['azul']:
                    self.puntos += 200
                    self.comidos += 1
                    f.update(pos=self.casa, prev=self.casa, azul=False, casa=10)
                else:
                    self.morir('atrapado')
                    return

    def paso(self, a):
        q = {'ve_pildora': lambda: self._paso_a(self.pildoras) or self._paso_a(self.poder),
             've_poder': lambda: self._paso_a(self.poder),
             'huye': self._paso_huye,
             'caza': lambda: self._paso_a([f['pos'] for f in self._activos(True)])}[a]()
        self.pac_prev = self.pac
        if q is not None:
            self.pac = q
        if self.pac in self.pildoras:
            self.pildoras.discard(self.pac); self.puntos += 10
        elif self.pac in self.poder:
            self.poder.discard(self.pac); self.puntos += 50
            self.azul_t = self.dur_azul
            for f in self._activos():
                f['azul'] = True
        for f in self.fantasmas:
            f['prev'] = f['pos']
        self._choques()
        if self.terminado:
            return
        if not self.pildoras and not self.poder:
            self.puntos += 500
            self.morir('limpió el laberinto')
            return
        # fantasmas
        for k, f in enumerate(self.fantasmas):
            if f['casa'] > 0:
                f['casa'] -= 1
                continue
            if self.rng.random() > (self.vel * (0.5 if f['azul'] else 1)):
                continue
            ops = [mover(f['pos'], d) for d in range(4) if mover(f['pos'], d) in self.piso]
            if len(ops) > 1 and f['prev'] in ops and f['prev'] != f['pos']:
                ops.remove(f['prev'])
            if self.rng.random() < (self.p_persigue if k == 0 else self.p_persigue2):
                elige = (max if f['azul'] else min)(ops, key=lambda p: self._d(p, self.pac))
            else:
                elige = self.rng.choice(ops)
            f['prev'], f['pos'] = f['pos'], elige
        self.pac_prev = self.pac
        self._choques_tras_fantasmas()
        if self.azul_t > 0:
            self.azul_t -= 1
            if self.azul_t == 0:
                for f in self.fantasmas:
                    f['azul'] = False

    def _choques_tras_fantasmas(self):
        for f in self._activos():
            if f['pos'] == self.pac or (f['pos'] == self.pac_prev and f['prev'] == self.pac):
                if f['azul']:
                    self.puntos += 200
                    self.comidos += 1
                    f.update(pos=self.casa, prev=self.casa, azul=False, casa=10)
                else:
                    self.morir('atrapado')
                    return

    def puntaje(self):
        return self.puntos

    def dibujo(self):
        g = [['#' if (x, y) not in self.piso else ' ' for x in range(self.W)] for y in range(self.H)]
        for x, y in self.pildoras: g[y][x] = '.'
        for x, y in self.poder: g[y][x] = 'o'
        g[self.casa[1]][self.casa[0]] = 'h'
        for f in self.fantasmas:
            if f['casa'] == 0:
                g[f['pos'][1]][f['pos'][0]] = 'g' if f['azul'] else 'G'
        g[self.pac[1]][self.pac[0]] = 'C'
        return [''.join(r) for r in g]

    def texto(self):
        return f'· píldoras {len(self.pildoras)} · azul {self.azul_t}'


# ================================================================ 2 · Tron
class Tron(Base):
    NOMBRE = 'Tron'
    DESCRIPCION = 'Sobrevive más turnos que el bot rival. Los dos dejan una estela permanente; chocar es perder.'
    MAX_TURNOS = 600
    UMBRALES = dict(bot_cerca=4)
    PALETA = {'#': '#3a4450', 'p': '#1f7a8c', 'P': '#5ff2ff', 'b': '#8c3a1f', 'B': '#ff9f43', '.': '#101418'}

    def iniciar(self):
        c = self.cfg
        self.W = self.H = c.get('tamano', 25)
        borde = {(x, y) for x in range(self.W) for y in range(self.H) if x in (0, self.W - 1) or y in (0, self.H - 1)}
        self.muros = borde | {tuple(p) for p in c.get('obstaculos', [])}
        self.azar = c.get('azar_bot', 0.15)

        def libre_frente(p, d):
            return all(mover(p, d, k) not in self.muros for k in range(0, 4))
        while True:
            self.p = (self.rng.randint(3, 6), self.rng.randint(3, self.H - 4))
            self.b = (self.rng.randint(self.W - 7, self.W - 4), self.rng.randint(3, self.H - 4))
            if libre_frente(self.p, 1) and libre_frente(self.b, 3):
                break
        self.dp, self.db = 1, 3
        self.ocup = set(self.muros) | {self.p, self.b}
        self.estela_p, self.estela_b = [self.p], [self.b]
        self.vivos = 0
        self.gano = False
        self.SENSORES = ['muro_adelante', 'muro_izq', 'muro_der', 'mas_espacio_izq', 'mas_espacio_adelante',
                         'bot_adelante', 'bot_cerca', 'separados', 'region_mayor']
        self.ACCIONES = ['avanza', 'izq', 'der']

    def _libre(self, q):
        return q not in self.ocup

    def _espacio(self, q, tope=200):
        k = ('esp', q, tope)
        if k not in self._memo:
            self._memo[k] = len(relleno_libre(q, self.ocup, tope))
        return self._memo[k]

    def _region(self, pos):
        k = ('reg', pos)
        if k not in self._memo:
            reg = set()
            for d in range(4):
                q = mover(pos, d)
                if q not in reg and self._libre(q):
                    reg |= relleno_libre(q, self.ocup)
            self._memo[k] = reg
        return self._memo[k]

    def s_muro_adelante(self): return not self._libre(mover(self.p, self.dp))
    def s_muro_izq(self): return not self._libre(mover(self.p, self.girar(self.dp, 'izq')))
    def s_muro_der(self): return not self._libre(mover(self.p, self.girar(self.dp, 'der')))

    def s_mas_espacio_izq(self):
        return self._espacio(mover(self.p, self.girar(self.dp, 'izq'))) > self._espacio(mover(self.p, self.girar(self.dp, 'der')))

    def s_mas_espacio_adelante(self):
        f = self._espacio(mover(self.p, self.dp))
        return f > 0 and f >= max(self._espacio(mover(self.p, self.girar(self.dp, 'izq'))),
                                  self._espacio(mover(self.p, self.girar(self.dp, 'der'))))

    def s_bot_adelante(self): return self.hacia(self.p, self.dp, self.b)
    def s_bot_cerca(self): return manhattan(self.p, self.b) <= self.U['bot_cerca']

    def s_separados(self):
        reg = self._region(self.p)
        return not any(mover(self.b, d) in reg for d in range(4))

    def s_region_mayor(self):
        return len(self._region(self.p)) > len(self._region(self.b))

    def paso(self, a):
        self.dp = self.girar(self.dp, a)
        np_ = mover(self.p, self.dp)
        ops = [(self.girar(self.db, l), mover(self.b, self.girar(self.db, l))) for l in ('avanza', 'izq', 'der')]
        libres = [o for o in ops if self._libre(o[1])]
        if not libres:
            self.db, nb = ops[0]
        elif self.rng.random() < self.azar:
            self.db, nb = self.rng.choice(libres)
        else:
            self.db, nb = max(libres, key=lambda o: self._espacio(o[1], 100))
        muere_p, muere_b = np_ in self.ocup, nb in self.ocup
        if np_ == nb:
            muere_p = muere_b = True
        self.p, self.b = np_, nb
        self.ocup |= {np_, nb}
        self.estela_p.append(np_)
        self.estela_b.append(nb)
        if muere_p and muere_b:
            self.morir('empate')
        elif muere_p:
            self.morir('chocaste')
        elif muere_b:
            self.gano = True
            self.vivos += 1
            self.morir('el bot chocó: ganaste')
        else:
            self.vivos += 1

    def puntaje(self):
        return self.vivos + 300 * self.gano

    def dibujo(self):
        g = [['.'] * self.W for _ in range(self.H)]
        for x, y in self.muros: g[y][x] = '#'
        for x, y in self.estela_p: g[y][x] = 'p'
        for x, y in self.estela_b: g[y][x] = 'b'
        g[self.p[1]][self.p[0]] = 'P'
        g[self.b[1]][self.b[0]] = 'B'
        return [''.join(r) for r in g]


# ================================================================ 3-4 · Snake (A clásico, B con veneno)
class Snake(Base):
    NOMBRE = 'Snake'
    DESCRIPCION = 'Come lo más posible sin chocar con los muros ni con tu cuerpo. Mueres de hambre si pasas (100 + 2 × largo) turnos sin comer.'
    MAX_TURNOS = 1500
    UMBRALES = dict(comida_por_irse=15)
    PALETA = {'#': '#3a4450', 'o': '#3fbf5f', 'H': '#9cff57', '*': '#ff5c5c', 'v': '#b45cff', '.': '#101418'}

    def iniciar(self):
        c = self.cfg
        self.B = c.get('variante', 'A') == 'B'
        if self.B:
            self.NOMBRE = 'Snake B (con veneno)'
        self.W, self.H = c.get('ancho', 20), c.get('alto', 20)
        borde = {(x, y) for x in range(self.W) for y in range(self.H) if x in (0, self.W - 1) or y in (0, self.H - 1)}
        self.muros = borde | {tuple(p) for p in c.get('muros', [])}
        largo = c.get('largo_inicial', 4 if self.B else 3)
        cx, cy = self.W // 2, self.H // 2
        self.cuerpo = deque((cx - i, cy) for i in range(largo))
        self.ocup = set(self.cuerpo)
        self.dir = 1
        self.hambre_base, self.hambre_k = c.get('hambre_base', 100), c.get('hambre_por_largo', 2)
        self.comidas = self.venenos_comidos = self.sin_comer = 0
        self.venenos = set()
        self.comida = self._libre_al_azar()
        self.edad_comida = 0
        self.vida_comida = c.get('vida_comida', 60)
        self.cambio_veneno = c.get('cambio_veneno', 40)
        if self.B:
            for _ in range(c.get('venenos', 3)):
                self.venenos.add(self._libre_al_azar())
        self.SENSORES = ['peligro_adelante', 'peligro_izq', 'peligro_der', 'comida_adelante', 'comida_izq',
                         'comida_der', 'espacio_izq_mayor', 'encierro_adelante', 'encierro_izq', 'encierro_der']
        if self.B:
            self.SENSORES += ['veneno_adelante', 'veneno_izq', 'veneno_der', 'comida_por_irse']
        self.ACCIONES = ['avanza', 'izq', 'der']

    def _libre_al_azar(self):
        libres = [(x, y) for x in range(self.W) for y in range(self.H)
                  if (x, y) not in self.muros and (x, y) not in self.ocup and (x, y) not in self.venenos
                  and (x, y) != getattr(self, 'comida', None)]
        return self.rng.choice(libres) if libres else None

    def _vecina(self, lado):
        return mover(self.cuerpo[0], self.girar(self.dir, lado))

    def _bloqueada(self, q):
        return q in self.muros or (q in self.ocup and q != self.cuerpo[-1])

    def _espacio(self, q, tope):
        bloq = self.muros | (self.ocup - {self.cuerpo[-1]})
        return len(relleno_libre(q, bloq, tope))

    def s_peligro_adelante(self): return self._bloqueada(self._vecina('adelante'))
    def s_peligro_izq(self): return self._bloqueada(self._vecina('izq'))
    def s_peligro_der(self): return self._bloqueada(self._vecina('der'))
    def s_comida_adelante(self): return self.hacia(self.cuerpo[0], self.dir, self.comida)
    def s_comida_izq(self): return self.hacia(self.cuerpo[0], self.girar(self.dir, 'izq'), self.comida)
    def s_comida_der(self): return self.hacia(self.cuerpo[0], self.girar(self.dir, 'der'), self.comida)

    def s_espacio_izq_mayor(self):
        tope = 2 * len(self.cuerpo) + 20
        return self._espacio(self._vecina('izq'), tope) > self._espacio(self._vecina('der'), tope)

    def _encierro(self, lado):
        n = len(self.cuerpo)
        return self._espacio(self._vecina(lado), n + 1) <= n

    def s_encierro_adelante(self): return self._encierro('adelante')
    def s_encierro_izq(self): return self._encierro('izq')
    def s_encierro_der(self): return self._encierro('der')
    def s_veneno_adelante(self): return self._vecina('adelante') in self.venenos
    def s_veneno_izq(self): return self._vecina('izq') in self.venenos
    def s_veneno_der(self): return self._vecina('der') in self.venenos
    def s_comida_por_irse(self): return self.vida_comida - self.edad_comida <= self.U['comida_por_irse']

    def paso(self, a):
        self.dir = self.girar(self.dir, a)
        nueva = mover(self.cuerpo[0], self.dir)
        come = nueva == self.comida
        if not come:
            self.ocup.discard(self.cuerpo.pop())
        if nueva in self.muros or nueva in self.ocup:
            self.morir('choque')
            return
        self.cuerpo.appendleft(nueva)
        self.ocup.add(nueva)
        self.sin_comer += 1
        if come:
            self.comidas += 1
            self.sin_comer = 0
            self.comida = self._libre_al_azar()
            self.edad_comida = 0
            if self.comida is None:
                self.morir('llenó el tablero')
                return
        if nueva in self.venenos:
            self.venenos.discard(nueva)
            self.venenos_comidos += 1
            for _ in range(2):
                if len(self.cuerpo) > 1:
                    self.ocup.discard(self.cuerpo.pop())
            if len(self.cuerpo) < 2:
                self.morir('veneno')
                return
            self.venenos.add(self._libre_al_azar())
        if self.B:
            self.edad_comida += 1
            if self.edad_comida >= self.vida_comida:
                self.comida, self.edad_comida = None, 0
                self.comida = self._libre_al_azar()
            if self.turno % self.cambio_veneno == 0:
                n = len(self.venenos)
                self.venenos = set()
                for _ in range(n):
                    self.venenos.add(self._libre_al_azar())
        if self.sin_comer >= self.hambre_base + self.hambre_k * len(self.cuerpo):
            self.morir('hambre')

    def puntaje(self):
        return 100 * self.comidas - 50 * self.venenos_comidos + self.turno / 10

    def dibujo(self):
        g = [['.'] * self.W for _ in range(self.H)]
        for x, y in self.muros: g[y][x] = '#'
        for x, y in self.venenos: g[y][x] = 'v'
        if self.comida: g[self.comida[1]][self.comida[0]] = '*'
        for k, (x, y) in enumerate(self.cuerpo): g[y][x] = 'H' if k == 0 else 'o'
        return [''.join(r) for r in g]

    def texto(self):
        return f'· comidas {self.comidas} · largo {len(self.cuerpo)}'


# ================================================================ 5 · Minero con rocas
class Minero(Base):
    NOMBRE = 'Minero con rocas'
    DESCRIPCION = 'Junta la cuota de gemas y sal. Las rocas caen si debajo queda vacío; solo te mata una roca que ya viene cayendo.'
    MAX_TURNOS = 300
    UMBRALES = dict(gema_cerca=5, faltan_pocas=2, encerrado=3)
    PALETA = {'#': '#4a4f5c', ':': '#6b4a2b', ' ': '#141010', 'r': '#9a9a9a', 'R': '#e0e0e0', '*': '#3fe0ff',
              'E': '#5a2a2a', 'X': '#39ff88', 'M': '#ffd23f'}
    PASABLE = ': *'

    def iniciar(self):
        c = self.cfg
        self.W, self.H = c.get('ancho', 20), c.get('alto', 12)
        self.cuota = c.get('cuota', 10)
        for _ in range(500):
            if self._generar(c.get('densidad_rocas', 0.22), c.get('gemas', 14)):
                break
        self.cayendo = set()
        self.gemas = 0
        self.abierta = False
        self.salio = False
        self.SENSORES = ['roca_encima', 'peligro_encima', 'paso_peligroso', 'salida_abierta', 'gema_cerca',
                         'gema_bajo_roca', 'faltan_pocas', 'encerrado']
        self.ACCIONES = ['ve_gema', 've_salida', 'esquiva', 'espera']

    def _generar(self, dens, n_gemas):
        W, H, r = self.W, self.H, self.rng
        g = [['#' if x in (0, W - 1) or y in (0, H - 1) else ':' for x in range(W)] for y in range(H)]
        for y in range(1, H - 1):
            for x in range(1, W - 1):
                u = r.random()
                if u < dens:
                    g[y][x] = 'r'
                elif u < dens + 0.06:
                    g[y][x] = ' '
        self.pos = (1, 1)
        g[1][1] = ' '
        if g[2][1] == 'r':
            g[2][1] = ':'
        libres = [(x, y) for y in range(1, H - 1) for x in range(1, W - 1) if (x, y) != (1, 1) and g[y][x] != 'r']
        for x, y in r.sample(libres, n_gemas):
            g[y][x] = '*'
        candidatos = [(x, y) for y in range(H // 2, H - 1) for x in range(W // 2, W - 1) if g[y][x] in ': ']
        ex, ey = r.choice(candidatos)
        g[ey][ex] = 'E'
        self.salida = (ex, ey)
        self.g = g
        alcanzable = relleno(self.pos, lambda p: self.g[p[1]][p[0]] in self.PASABLE)
        gemas = sum(1 for p in alcanzable if self.g[p[1]][p[0]] == '*')
        junto_salida = any(mover(self.salida, d) in alcanzable for d in range(4))
        return gemas >= self.cuota and junto_salida

    def _c(self, p):
        return self.g[p[1]][p[0]]

    def _pasable(self, p):
        return self._c(p) in self.PASABLE

    def _dir_gema(self):
        d, _ = paso_hacia(self.pos, lambda p: self._c(p) == '*', self._pasable)
        return d

    def _dir_salida(self):
        if not self.abierta:
            return None
        d, _ = paso_hacia(self.pos, lambda p: p == self.salida, self._pasable)
        return d

    def _cae_sobre(self, q):
        """Hay un objeto cayendo a 1 o 2 casillas arriba de q."""
        return any((q[0], q[1] - k) in self.cayendo for k in (1, 2))

    def _seguro(self, q, d):
        if not self._pasable(q) or self._cae_sobre(q):
            return False
        return not (d == 2 and self._c((self.pos[0], self.pos[1] - 1)) in 'r*')

    def _dir_esquiva(self):
        for d in (1, 3, 0, 2):
            if self._seguro(mover(self.pos, d), d):
                return d
        return None

    # sensores
    def s_roca_encima(self): return self._c((self.pos[0], self.pos[1] - 1)) in 'r*'

    def s_paso_peligroso(self):
        d = self._dir_gema()
        if d is None:
            return False
        q = mover(self.pos, d)
        return self._cae_sobre(q) or (d == 2 and self.s_roca_encima())

    def s_peligro_encima(self):
        return self._cae_sobre(self.pos)

    def s_salida_abierta(self): return self.abierta

    def s_gema_cerca(self):
        dist = distancias(self.pos, self._pasable)
        return any(self._c(p) == '*' and dd <= self.U['gema_cerca'] for p, dd in dist.items())

    def s_gema_bajo_roca(self):
        dist = distancias(self.pos, self._pasable)
        gemas = [p for p in dist if self._c(p) == '*']
        if not gemas:
            return False
        g = min(gemas, key=lambda p: dist[p])
        return self._c((g[0], g[1] - 1)) in 'r*'

    def s_faltan_pocas(self): return 0 < self.cuota - self.gemas <= self.U['faltan_pocas']
    def s_encerrado(self): return len(relleno(self.pos, lambda p: p == self.pos or self._pasable(p), 10)) - 1 <= self.U['encerrado']

    # dinámica
    def _mover(self, d):
        if d is None:
            return
        t = mover(self.pos, d)
        c = self._c(t)
        if c in ': ':
            self.g[t[1]][t[0]] = ' '
            self.pos = t
        elif c == '*':
            self.g[t[1]][t[0]] = ' '
            self.pos = t
            self.gemas += 1
            if self.gemas >= self.cuota:
                self.abierta = True
        elif c == 'E' and self.abierta:
            self.pos = t
            self.salio = True
            self.morir('salió con las gemas')
        elif c == 'r' and d in (1, 3) and t not in self.cayendo:
            detras = mover(t, d)
            if self._c(detras) == ' ':
                self.g[detras[1]][detras[0]] = 'r'
                self.g[t[1]][t[0]] = ' '
                self.pos = t

    def _fisica(self):
        nuevos, movidos = set(), set()
        for y in range(self.H - 2, 0, -1):
            for x in range(1, self.W - 1):
                if (x, y) in movidos or self.g[y][x] not in 'r*':
                    continue
                abajo = (x, y + 1)
                if abajo == self.pos:
                    if (x, y) in self.cayendo:
                        self.morir('le cayó una roca')
                    continue
                cb = self._c(abajo)
                if cb == ' ':
                    self.g[y + 1][x], self.g[y][x] = self.g[y][x], ' '
                    nuevos.add(abajo); movidos.add(abajo)
                elif cb in 'r*':
                    for dx in (-1, 1):
                        lado, lado_abajo = (x + dx, y), (x + dx, y + 1)
                        if self._c(lado) == ' ' and self._c(lado_abajo) == ' ' and self.pos not in (lado, lado_abajo):
                            self.g[y][x + dx], self.g[y][x] = self.g[y][x], ' '
                            nuevos.add(lado); movidos.add(lado)
                            break
        self.cayendo = nuevos

    def paso(self, a):
        d = {'ve_gema': self._dir_gema, 've_salida': self._dir_salida,
             'esquiva': self._dir_esquiva, 'espera': lambda: None}[a]()
        self._mover(d)
        if self.terminado:
            return
        self._fisica()

    def puntaje(self):
        return 50 * self.gemas + 500 * self.salio

    def dibujo(self):
        g = [list(r) for r in self.g]
        for x, y in self.cayendo:
            if g[y][x] == 'r': g[y][x] = 'R'
        ex, ey = self.salida
        g[ey][ex] = 'X' if self.abierta else 'E'
        g[self.pos[1]][self.pos[0]] = 'M'
        return [''.join(r) for r in g]

    def texto(self):
        return f'· gemas {self.gemas}/{self.cuota}'


# ================================================================ 6-7 · Rana (A carretera, B carretera y río)
class Rana(Base):
    NOMBRE = 'Rana'
    DESCRIPCION = 'Cruza la carretera el mayor número de veces. Al llegar a la meta vuelves al inicio y sumas un cruce.'
    MAX_TURNOS = 300
    UMBRALES = dict(hueco_adelante=2, borde=1, fin_tronco=2)
    PALETA = {'_': '#2c2c34', '=': '#1c3d6e', 'A': '#ff5c5c', 'T': '#8b5a2b', 'S': '#2f5d3a', 'F': '#9cff57',
              'm': '#3f8f4f'}
    MARGEN = 3

    def iniciar(self):
        c = self.cfg
        self.B = c.get('variante', 'A') == 'B'
        if self.B:
            self.NOMBRE = 'Rana B (carretera y río)'
        self.W = c.get('ancho', 13)
        self.L = self.W + 2 * self.MARGEN
        self.carriles = []
        for k, cc in enumerate(c['carriles']):
            obj = []
            s = 0
            patron = random.Random(f'{c.get("semilla_mapa", 0)}-carril{k}')
            while s + cc['largo'] + cc['hueco_min'] <= self.L:
                obj.append(s)
                s += cc['largo'] + patron.randint(cc['hueco_min'], cc['hueco_max'])
            desfase = self.rng.randrange(self.L)
            self.carriles.append(dict(tipo=cc['tipo'], dir=cc['dir'], vel=cc['vel'], periodo=cc['periodo'],
                                      largo=cc['largo'], obj=[(o + desfase) % self.L for o in obj]))
        self.x, self.y = self.W // 2, 11
        self.mejor_y = 11
        self.cruces = 0
        self.SENSORES = ['auto_adelante', 'auto_izq', 'auto_der', 'auto_atras', 'auto_aqui', 'hueco_adelante',
                         'viene_de_izq', 'borde_izq', 'borde_der']
        if self.B:
            self.SENSORES += ['agua_adelante', 'agua_izq', 'agua_der', 'fin_tronco']
        self.ACCIONES = ['avanza', 'retrocede', 'izq', 'der', 'espera']

    def _carril(self, y):
        return self.carriles[y - 1] if 1 <= y <= 10 else None

    def _celdas(self, car, obj):
        out = set()
        for s in obj:
            for i in range(car['largo']):
                x = (s + i) % self.L - self.MARGEN
                if 0 <= x < self.W:
                    out.add(x)
        return out

    def _se_mueve(self, car, turno):
        return turno % car['periodo'] == 0

    def _futuro(self, car, n):
        """[(celdas barridas en la actualización k, celdas al final de k) for k=1..n]"""
        obj, res = list(car['obj']), []
        for k in range(1, n + 1):
            barrido = set()
            if self._se_mueve(car, self.turno + k):
                for _ in range(car['vel']):
                    obj = [(s + car['dir']) % self.L for s in obj]
                    barrido |= self._celdas(car, obj)
            fin = self._celdas(car, obj)
            res.append((barrido | fin, fin))
        return res

    def _peligro_auto(self, x, y):
        car = self._carril(y)
        if car is None or car['tipo'] != 'auto' or not 0 <= x < self.W:
            return False
        return x in self._celdas(car, car['obj']) or x in self._futuro(car, 1)[0][0]

    def _agua(self, x, y):
        car = self._carril(y)
        if car is None or car['tipo'] != 'tronco' or not 0 <= x < self.W:
            return False
        return x not in self._celdas(car, car['obj'])

    def s_auto_adelante(self): return self._peligro_auto(self.x, self.y - 1)
    def s_auto_atras(self): return self._peligro_auto(self.x, self.y + 1)
    def s_auto_izq(self): return self._peligro_auto(self.x - 1, self.y)
    def s_auto_der(self): return self._peligro_auto(self.x + 1, self.y)

    def s_auto_aqui(self):
        car = self._carril(self.y)
        return bool(car and car['tipo'] == 'auto' and self.x in self._futuro(car, 1)[0][0])

    def s_hueco_adelante(self):
        y = self.y - 1
        car = self._carril(y)
        if car is None:
            return True
        if car['tipo'] == 'tronco':
            return self.x in self._celdas(car, car['obj'])
        n = self.U['hueco_adelante']
        return self.x not in self._celdas(car, car['obj']) and all(self.x not in b for b, _ in self._futuro(car, n))

    def s_viene_de_izq(self):
        car = self._carril(self.y - 1)
        return bool(car and car['dir'] == 1)

    def s_borde_izq(self): return self.x <= self.U['borde']
    def s_borde_der(self): return self.x >= self.W - 1 - self.U['borde']
    def s_agua_adelante(self): return self._agua(self.x, self.y - 1)
    def s_agua_izq(self): return self._agua(self.x - 1, self.y)
    def s_agua_der(self): return self._agua(self.x + 1, self.y)

    def s_fin_tronco(self):
        car = self._carril(self.y)
        if not car or car['tipo'] != 'tronco':
            return False
        x = self.x
        for k in range(1, self.U['fin_tronco'] + 1):
            if self._se_mueve(car, self.turno + k):
                x += car['dir'] * car['vel']
            if not 0 <= x < self.W:
                return True
        return False

    def paso(self, a):
        dx, dy = {'avanza': (0, -1), 'retrocede': (0, 1), 'izq': (-1, 0), 'der': (1, 0), 'espera': (0, 0)}[a]
        self.x = min(self.W - 1, max(0, self.x + dx))
        self.y = min(11, max(0, self.y + dy))
        self.mejor_y = min(self.mejor_y, self.y)
        if self.y == 0:
            self.cruces += 1
            self.x, self.y, self.mejor_y = self.W // 2, 11, 11
        car = self._carril(self.y)
        if car:
            ahora = self._celdas(car, car['obj'])
            if car['tipo'] == 'auto' and self.x in ahora:
                self.morir('atropellada'); return
            if car['tipo'] == 'tronco' and self.x not in ahora:
                self.morir('cayó al agua'); return
        for k, c2 in enumerate(self.carriles, start=1):
            if not self._se_mueve(c2, self.turno):
                continue
            for _ in range(c2['vel']):
                c2['obj'] = [(s + c2['dir']) % self.L for s in c2['obj']]
                if k == self.y and not self.terminado:
                    if c2['tipo'] == 'tronco':
                        self.x += c2['dir']
                        if not 0 <= self.x < self.W:
                            self.x = min(self.W - 1, max(0, self.x))
                            self.morir('el tronco la sacó por el borde')
                    elif self.x in self._celdas(c2, c2['obj']):
                        self.morir('atropellada')

    def puntaje(self):
        return 100 * self.cruces + 10 * (11 - self.mejor_y)

    def dibujo(self):
        filas = []
        for y in range(12):
            car = self._carril(y)
            if car is None:
                fila = ['m' if y == 0 else 'S'] * self.W
            else:
                base = '=' if car['tipo'] == 'tronco' else '_'
                obj = 'T' if car['tipo'] == 'tronco' else 'A'
                cel = self._celdas(car, car['obj'])
                fila = [obj if x in cel else base for x in range(self.W)]
            if y == self.y:
                fila[self.x] = 'F'
            filas.append(''.join(fila))
        return filas

    def texto(self):
        return f'· cruces {self.cruces}'


# ================================================================ 8-9 · Bombero (A fuego, B con viento)
class Bombero(Base):
    NOMBRE = 'Bombero'
    DESCRIPCION = 'Salva el bosque y sobre todo el pueblo (cada casa vale 10 árboles). El fuego se propaga a árboles y casas vecinas. Avanzas 1 casilla por turno y tu manguera apaga el fuego a 1 casilla de ti; cortar hace un cortafuego en tu casilla y sus 4 vecinas.'
    MAX_TURNOS = 300
    UMBRALES = dict(fuego_cerca=3, fuego_lejos=8, frente_grande=6, pocos_focos=2, claro_cerca=2,
                    viento_cambia_pronto=10, pueblo_amenazado=6, cerca_del_pueblo=3)
    PALETA = {'T': '#2f7d32', ' ': '#3b3326', 'F': '#ff6a00', 'a': '#555555', 'c': '#c9a36b', 'B': '#4da3ff',
              'H': '#e0c060'}

    def iniciar(self):
        c = self.cfg
        self.B = c.get('variante', 'A') == 'B'
        if self.B:
            self.NOMBRE = 'Bombero B (con viento)'
        self.W = self.H = c.get('tamano', 20)
        mapa = random.Random(f'{c.get("semilla_mapa", 0)}-claros')
        self.g = [['T'] * self.W for _ in range(self.H)]
        for _ in range(c.get('claros', 7)):
            cx, cy, r = mapa.randrange(self.W), mapa.randrange(self.H), mapa.randint(1, 2)
            for y in range(cy - r, cy + r + 1):
                for x in range(cx - r, cx + r + 1):
                    if 0 <= x < self.W and 0 <= y < self.H and manhattan((x, y), (cx, cy)) <= r + 1:
                        self.g[y][x] = ' '
        self.pos = (self.W // 2, self.H // 2)
        lado = c.get('pueblo', 3)
        esquinas = [(1, 1), (self.W - 1 - lado, 1), (1, self.H - 1 - lado), (self.W - 1 - lado, self.H - 1 - lado)]
        px, py = esquinas[mapa.randrange(4)]
        self.casas = {(px + i, py + k) for i in range(lado) for k in range(lado)}
        for x, y in self.casas:
            self.g[y][x] = 'H'
        self.fuego = {}
        arboles = [(x, y) for y in range(self.H) for x in range(self.W)
                   if self.g[y][x] == 'T' and manhattan((x, y), self.pos) >= 6
                   and min(manhattan((x, y), h) for h in self.casas) >= 5]
        for x, y in self.rng.sample(arboles, c.get('focos', 3)):
            self.g[y][x] = 'F'
            self.fuego[(x, y)] = 3
        self.p = c.get('p', 0.3)
        self.p_favor, self.p_contra, self.p_lado = c.get('p_favor', 0.6), c.get('p_contra', 0.1), c.get('p_lado', 0.3)
        self.cambio_viento = c.get('cambio_viento', 50)
        self._sal = self.rng.randrange(2 ** 31)
        self.vel = c.get('vel_bombero', 1)
        self.manguera = c.get('manguera', 1)
        self.radio_corte = c.get('radio_corte', 1)
        self.viento = self.rng.randrange(4)
        self.SENSORES = ['fuego_junto', 'fuego_cerca', 'fuego_lejos', 'sobre_arbol', 'arbol_en_peligro',
                         'frente_grande', 'pocos_focos', 'claro_cerca', 'pueblo_amenazado', 'cerca_del_pueblo']
        self.ACCIONES = ['ve_fuego', 've_frente', 'corta', 've_fuego_pueblo']
        if self.B:
            self.SENSORES += ['viene_hacia_mi', 'viento_cambia_pronto']
            self.ACCIONES += ['ve_corte']

    def _dentro(self, p):
        return 0 <= p[0] < self.W and 0 <= p[1] < self.H

    def _c(self, p):
        return self.g[p[1]][p[0]]

    def _dado(self, q, d):
        """Azar fijo por (casilla, turno, dirección): con la misma semilla el fuego es igual para todos."""
        m = 0xFFFFFFFFFFFFFFFF
        z = ((((self._sal * 1000003 + q[0]) * 1000003 + q[1]) * 1000003 + self.turno) * 4 + d + 0x9E3779B97F4A7C15) & m
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & m
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & m
        return ((z ^ (z >> 31)) >> 11) / 9007199254740992

    def _frente(self):
        return [(x, y) for y in range(self.H) for x in range(self.W) if self.g[y][x] == 'T'
                and any(self._dentro(mover((x, y), d)) and self._c(mover((x, y), d)) == 'F' for d in range(4))]

    def _cercano(self, puntos):
        return min(puntos, key=lambda p: manhattan(p, self.pos)) if puntos else None

    def _paso(self, meta):
        if meta is None or meta == self.pos:
            return None
        dx, dy = meta[0] - self.pos[0], meta[1] - self.pos[1]
        if abs(dx) >= abs(dy):
            return 1 if dx > 0 else 3
        return 2 if dy > 0 else 0

    def _meta_corte(self):
        f = self._cercano(list(self.fuego))
        if f is None:
            return None
        x, y = mover(f, self.viento, 3)
        return (min(self.W - 1, max(0, x)), min(self.H - 1, max(0, y)))

    # sensores
    def s_fuego_junto(self):
        return any(self._dentro(mover(self.pos, d)) and self._c(mover(self.pos, d)) == 'F' for d in range(4))

    def _dist_fuego(self):
        return min((manhattan(p, self.pos) for p in self.fuego), default=999)

    def s_fuego_cerca(self): return self._dist_fuego() <= self.U['fuego_cerca']
    def s_fuego_lejos(self): return self._dist_fuego() > self.U['fuego_lejos']
    def s_sobre_arbol(self): return self._c(self.pos) == 'T'
    def s_arbol_en_peligro(self): return self.s_sobre_arbol() and self.s_fuego_junto()
    def s_frente_grande(self): return len(self._frente()) >= self.U['frente_grande']
    def s_pocos_focos(self): return len(self.fuego) <= self.U['pocos_focos']

    def s_claro_cerca(self):
        k = self.U['claro_cerca']
        return any(self._dentro((x, y)) and self.g[y][x] in ' ac'
                   for y in range(self.pos[1] - k, self.pos[1] + k + 1)
                   for x in range(self.pos[0] - k, self.pos[0] + k + 1) if manhattan((x, y), self.pos) <= k)

    def _dist_pueblo(self, p):
        return min(manhattan(p, h) for h in self.casas)

    def _fuego_pueblo(self):
        return min(self.fuego, key=self._dist_pueblo) if self.fuego else None

    def s_pueblo_amenazado(self):
        return any(self._dist_pueblo(f) <= self.U['pueblo_amenazado'] for f in self.fuego)

    def s_cerca_del_pueblo(self):
        return self._dist_pueblo(self.pos) <= self.U['cerca_del_pueblo']

    def s_viene_hacia_mi(self):
        f = self._cercano(list(self.fuego))
        return f is not None and self.hacia(f, self.viento, self.pos)

    def s_viento_cambia_pronto(self):
        return self.cambio_viento - (self.turno % self.cambio_viento) <= self.U['viento_cambia_pronto']

    # dinámica
    def _apagar(self):
        r = self.manguera
        for p_ in list(self.fuego):
            if manhattan(p_, self.pos) <= r:
                del self.fuego[p_]
                self.g[p_[1]][p_[0]] = 'a'

    def paso(self, a):
        if a == 'corta':
            for q in [self.pos] + [mover(self.pos, d) for d in range(4)] * (self.radio_corte > 0):
                if self._dentro(q) and self._c(q) == 'T':
                    self.g[q[1]][q[0]] = 'c'
        else:
            meta = {'ve_fuego': lambda: self._cercano(list(self.fuego)),
                    've_frente': lambda: self._cercano(self._frente()),
                    've_corte': self._meta_corte, 've_fuego_pueblo': self._fuego_pueblo}[a]()
            for _ in range(self.vel):
                d = self._paso(meta)
                if d is None:
                    break
                self.pos = mover(self.pos, d)
                self._apagar()
        nuevos = []
        for (x, y) in list(self.fuego):
            for d in range(4):
                q = mover((x, y), d)
                if not self._dentro(q) or self._c(q) not in 'TH' or q == self.pos:
                    continue
                if self.B:
                    p = self.p_favor if d == self.viento else self.p_contra if d == (self.viento + 2) % 4 else self.p_lado
                else:
                    p = self.p
                if self._dado(q, d) < p:
                    nuevos.append(q)
        for p_ in list(self.fuego):
            self.fuego[p_] -= 1
            if self.fuego[p_] == 0:
                del self.fuego[p_]
                self.g[p_[1]][p_[0]] = 'a'
        for q in nuevos:
            if self._c(q) in 'TH':
                self.g[q[1]][q[0]] = 'F'
                self.fuego[q] = 3
        if self.B and self.turno % self.cambio_viento == 0:
            self.viento = self.rng.choice([d for d in range(4) if d != self.viento])
        if not self.fuego:
            self.morir('fuego apagado')

    def puntaje(self):
        return sum(r.count('T') for r in self.g) + 10 * sum(r.count('H') for r in self.g)

    def dibujo(self):
        g = [list(r) for r in self.g]
        g[self.pos[1]][self.pos[0]] = 'B'
        return [''.join(r) for r in g]

    def texto(self):
        t = f"· árboles {sum(r.count('T') for r in self.g)} · casas {sum(r.count('H') for r in self.g)} · focos {len(self.fuego)}"
        return t + (f' · viento {NOMBRE_DIR[self.viento]}' if self.B else '')


# ================================================================ 10 · Explorador con niebla
class Explorador(Base):
    NOMBRE = 'Explorador con niebla'
    DESCRIPCION = 'Encuentra la salida con las llaves necesarias. Solo ves a 2 casillas y el mapa se revela al explorar.'
    MAX_TURNOS = 600
    PALETA = {'#': '#4a4f5c', ' ': '#d8d2c0', '?': '#15161a', 'K': '#ffd23f', 'D': '#a0522d', 'X': '#39ff88',
              '@': '#4da3ff', 'v': '#b9b2a0'}

    def iniciar(self):
        c = self.cfg
        self.W = self.H = c.get('tamano', 21)
        self.vision = c.get('vision', 2)
        n = c.get('puertas', 3)
        self.piso = laberinto(self.W, self.H, self.rng)
        self.pos, self.dir = (1, 1), 1
        dist = distancias(self.pos, self.piso.__contains__)
        self.salida = max(dist, key=dist.get)
        camino = [self.salida]                      # camino único inicio → salida
        while camino[-1] != self.pos:
            p = camino[-1]
            camino.append(next(q for q in (mover(p, d) for d in range(4)) if dist.get(q) == dist[p] - 1))
        camino.reverse()
        idx = [int(len(camino) * (k + 1) / (n + 1)) for k in range(n)]
        self.puertas = {camino[i]: k for k, i in enumerate(idx)}           # celda -> número de puerta
        self.llaves = {}
        previo = set()
        for k in range(n):
            cerradas = {p for p, kk in self.puertas.items() if kk >= k}
            region = relleno(self.pos, lambda p: p in self.piso and p not in cerradas)
            nuevas = [p for p in region - previo if p != self.pos and p not in self.llaves and p not in self.puertas]
            self.llaves[self.rng.choice(nuevas or sorted(region - {self.pos} - set(self.puertas) - set(self.llaves)))] = k
            previo = region
        self.con_llave, self.abiertas = set(), set()
        self.vistas, self.pisadas = set(), {self.pos: 1}
        self.salio = False
        self._mirar()
        self.SENSORES = ['pared_adelante', 'pared_izq', 'pared_der', 'nueva_adelante', 'nueva_izq', 'nueva_der',
                         'vio_llave', 'puede_abrir', 'vio_salida', 'tiene_todas']
        self.ACCIONES = ['avanza', 'izq', 'der', 'atras', 've_llave', 've_puerta', 've_salida']

    def _mirar(self):
        v = self.vision
        for y in range(self.pos[1] - v, self.pos[1] + v + 1):
            for x in range(self.pos[0] - v, self.pos[0] + v + 1):
                if 0 <= x < self.W and 0 <= y < self.H and manhattan((x, y), self.pos) <= v:
                    self.vistas.add((x, y))

    def _cerrada(self, p):
        return p in self.puertas and p not in self.abiertas and self.puertas[p] not in self.con_llave

    def _pasable_visto(self, p):
        return p in self.vistas and p in self.piso and not self._cerrada(p)

    def _bloquea(self, p):
        return p not in self.piso or self._cerrada(p)

    def s_pared_adelante(self): return self._bloquea(mover(self.pos, self.dir))
    def s_pared_izq(self): return self._bloquea(mover(self.pos, self.girar(self.dir, 'izq')))
    def s_pared_der(self): return self._bloquea(mover(self.pos, self.girar(self.dir, 'der')))

    def _nueva(self, lado):
        q = mover(self.pos, self.girar(self.dir, lado))
        return q in self.piso and q not in self.pisadas

    def s_nueva_adelante(self): return self._nueva('adelante')
    def s_nueva_izq(self): return self._nueva('izq')
    def s_nueva_der(self): return self._nueva('der')
    def _llaves_vistas(self): return [p for p in self.llaves if p in self.vistas and self.llaves[p] not in self.con_llave]
    def s_vio_llave(self): return bool(self._llaves_vistas())

    def _puertas_abribles(self):
        return [p for p, k in self.puertas.items() if p in self.vistas and p not in self.abiertas and k in self.con_llave]

    def s_puede_abrir(self): return bool(self._puertas_abribles())
    def s_vio_salida(self): return self.salida in self.vistas
    def s_tiene_todas(self): return len(self.con_llave) == len(self.puertas)

    def _entrar(self, d):
        self.dir = d
        q = mover(self.pos, d)
        if self._bloquea(q):
            return
        if q in self.puertas:
            self.abiertas.add(q)
        self.pos = q
        self.pisadas[q] = self.pisadas.get(q, 0) + 1
        if q in self.llaves:
            self.con_llave.add(self.llaves[q])
        self._mirar()
        if q == self.salida:
            self.salio = True
            self.morir('salió')

    def _ir(self, metas):
        metas = set(metas)
        if not metas:
            return
        d, _ = paso_hacia(self.pos, lambda p: p in metas, self._pasable_visto)
        if d is not None:
            self._entrar(d)

    def paso(self, a):
        if a in ('avanza', 'izq', 'der', 'atras'):
            self._entrar(self.girar(self.dir, a))
        elif a == 've_llave':
            self._ir(self._llaves_vistas())
        elif a == 've_puerta':
            self._ir(self._puertas_abribles())
        elif a == 've_salida':
            self._ir([self.salida] if self.salida in self.vistas else [])

    def puntaje(self):
        if self.salio:
            return 1000 + (self.max_turnos - self.turno)
        return 2 * len(self.pisadas) + 100 * len(self.con_llave)

    def dibujo(self):
        g = []
        for y in range(self.H):
            fila = []
            for x in range(self.W):
                p = (x, y)
                if p not in self.vistas:
                    fila.append('?')
                elif p not in self.piso:
                    fila.append('#')
                elif p in self.puertas and p not in self.abiertas:
                    fila.append('D')
                elif p in self.llaves and self.llaves[p] not in self.con_llave:
                    fila.append('K')
                elif p == self.salida:
                    fila.append('X')
                else:
                    fila.append('v' if p in self.pisadas else ' ')
            g.append(fila)
        g[self.pos[1]][self.pos[0]] = '@'
        return [''.join(r) for r in g]

    def texto(self):
        return f'· llaves {len(self.con_llave)}/{len(self.puertas)}'


# ================================================================ fábrica y líneas base
JUEGOS = {'pacman': PacMan, 'tron': Tron, 'snake': Snake, 'minero': Minero, 'rana': Rana,
          'bombero': Bombero, 'explorador': Explorador}

_ESC_SNAKE = ['si_peligro_adelante', ['si_peligro_izq', 'der', 'izq'], 'avanza']
CODICIOSA = {
    'pacman': ['si_fantasma_muy_cerca', 'huye', 've_pildora'],
    'tron': ['si_muro_adelante', ['si_mas_espacio_izq', 'izq', 'der'], 'avanza'],
    'snake': ['si_comida_adelante', ['si_peligro_adelante', _ESC_SNAKE, 'avanza'],
              ['si_comida_izq', ['si_peligro_izq', _ESC_SNAKE, 'izq'],
               ['si_comida_der', ['si_peligro_der', _ESC_SNAKE, 'der'], _ESC_SNAKE]]],
    'minero': ['si_salida_abierta', 've_salida', 've_gema'],
    'rana': ['si_auto_adelante', 'espera', 'avanza'],
    'bombero': 've_fuego',
    'explorador': ['si_vio_llave', 've_llave', ['si_puede_abrir', 've_puerta', ['si_vio_salida', 've_salida',
                   ['si_pared_adelante', ['si_pared_izq', 'der', 'izq'], 'avanza']]]],
}


def Juego(instancia, semilla=0, grabar=False, max_turnos=None):
    """Crea una partida de tu juego. 'instancia' es la ruta a tu equipoXX.json (o un dict)."""
    cfg = instancia if isinstance(instancia, dict) else json.load(open(instancia, encoding='utf-8'))
    return JUEGOS[cfg['juego']](cfg, semilla, grabar, max_turnos)


def _ejecutar(nodo, j):
    if isinstance(nodo, str):
        j.accion(nodo)
    elif nodo[0] in ('prog2', 'prog3'):
        for h in nodo[1:]:
            _ejecutar(h, j)
    else:
        _ejecutar(nodo[1] if j.sensor(nodo[0][3:]) else nodo[2], j)


def linea_base(instancia, cual='codiciosa', semilla=0, grabar=False, max_turnos=None):
    """Corre la línea base ('codiciosa' o 'aleatoria') y devuelve la partida terminada."""
    j = Juego(instancia, semilla, grabar, max_turnos)
    try:
        if cual == 'aleatoria':
            azar = random.Random(f'aleatoria-{semilla}')
            while True:
                j.accion(azar.choice(j.ACCIONES))
        prog = CODICIOSA[j.cfg['juego']]
        while True:
            _ejecutar(prog, j)
    except FinDePartida:
        pass
    return j


def _texto_programa(t, nivel=0):
    pad = '    ' * nivel
    if isinstance(t, str):
        return pad + t
    return f'{pad}{t[0]}(\n' + ',\n'.join(_texto_programa(h, nivel + 1) for h in t[1:]) + ')'


def info(instancia):
    j = Juego(instancia)
    print(f'{j.NOMBRE}\n{j.DESCRIPCION}\n')
    print('Acciones (terminales):', ', '.join(j.ACCIONES))
    print('Sensores  (funciones si_<sensor>(a, b)):', ', '.join(j.SENSORES))
    print('Además: prog2(a, b) y prog3(a, b, c).')
    print(f'Turnos máximos por partida: {j.max_turnos}')
    if j.U:
        print('Umbrales de tu instancia:', ', '.join(f'{k} = {v}' for k, v in j.U.items()))
    print('\nCodiciosa:\n' + _texto_programa(CODICIOSA[j.cfg['juego']]))


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description='Simulador del proyecto de PG')
    ap.add_argument('instancia')
    ap.add_argument('--info', action='store_true')
    ap.add_argument('--base', choices=['codiciosa', 'aleatoria'])
    ap.add_argument('--semilla', type=int, default=0)
    ap.add_argument('--sin-visor', action='store_true')
    a = ap.parse_args()
    if a.info or not a.base:
        info(a.instancia)
    if a.base:
        j = linea_base(a.instancia, a.base, a.semilla, grabar=not a.sin_visor)
        print(f'{a.base} · semilla {a.semilla}: puntaje {j.puntaje():.1f} en {j.turno} turnos ({j.motivo})')
        if not a.sin_visor:
            j.ver()
