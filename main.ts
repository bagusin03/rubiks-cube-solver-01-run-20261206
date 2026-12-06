// Rubik's Cube solver — my own implementation of Kociemba's two-phase
// algorithm, written from scratch for the make.fun bounty
// rubiks-cube-solver-01-run-20261206.
//
// How it works:
//   Phase 1 reaches the subgroup H = <U,D,R2,F2,L2,B2> (twist=0, flip=0,
//   slice edges in the middle layer), guided by pruning tables.
//   Phase 2 solves inside H, guided by pruning tables.
//   Search: iterative-deepening DFS in both phases, deterministic fixed
//   NODE budget (never the wall clock), keeping the shortest solution
//   found until the budget is spent.
//   Each cube is tried in 3 orientations (UD, FB, RL axes) and via its
//   inverse, 4,000,000 nodes per attempt, best solution wins.
//   Coordinates: twist 2187, flip 2048, FRtoBR 11880, URFtoDLF 20160,
//   URtoUL 1320, UBtoDF 1320, URtoDF 20160, slice permutation 24, parity 2.
//   All move and pruning tables are built at startup by BFS (~1.5 s).
//   No network, no clock, no randomness: the same input always gives the
//   same output bytes.
//
// Move definitions (the 6 quarter-turns as cubie permutations) are the
// task's own definition, from the kit generator's cube model
// (generator/subject/cube.mjs, which "defines the 18 moves").

// Rubik's Cube solver — my own implementation of Kociemba's two-phase
// algorithm, written from scratch in this session.
//
// Design (standard published two-phase theory, implemented here
// independently — no code copied from min2phase / cubejs / kociemba):
//   Phase 1: reach the subgroup H = <U,D,R2,F2,L2,B2> (twist=0, flip=0,
//   slice edges in the middle layer), guided by pruning tables.
//   Phase 2: solve inside H, guided by pruning tables.
//   Search: iterative-deepening DFS in both phases, deterministic
//   fixed node budget (never the wall clock), keeps the shortest
//   solution found until the budget is spent.
//   Coordinates: twist 2187, flip 2048, FRtoBR 11880, URFtoDLF 20160,
//   URtoUL 1320, UBtoDF 1320, URtoDF 20160 (edges 0..5 among the 8
//   U/D-layer positions), slice permutation 24, corner parity 2.
//
// Move definitions (the 6 quarter-turns as cubie permutations) are the
// task's own definition, taken from the kit generator's cube model
// (generator/subject/cube.mjs, which "defines the 18 moves").

const FACES = 'URFDLB';

// Quarter-turn cubie transforms. For face f: newCp[i] = oldCp[CP[f][i]],
// newCo[i] = (oldCo[CP[f][i]] + CO[f][i]) % 3, and likewise edges.
const CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// ------------------------------------------------------------------ combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK[n] = [];
  for (let k = 0; k <= 12; k++) CNK[n][k] = k > n ? 0 : FACT[n] / (FACT[k] * FACT[n - k]);
}
// Index of a sorted position list p[0..k) chosen from n (combinadic).
function combIndex(p, k) {
  let a = 0;
  for (let i = 0; i < k; i++) a += CNK[p[i]][i + 1];
  return a;
}
// Inverse: positions of the combination with index a.
function combUnrank(a, k, n, out) {
  for (let i = k - 1; i >= 0; i--) {
    let p = i; // smallest p with C(p, i+1) > a, minus one; scan up
    while (p + 1 < n && CNK[p + 1][i + 1] <= a) p++;
    out[i] = p;
    a -= CNK[p][i + 1];
  }
  return out;
}
// Lehmer index of a permutation arr of 0..n-1.
function permIndex(arr, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (arr[j] < arr[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permUnrank(idx, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = avail.splice(q, 1)[0];
  }
  return out;
}

// ------------------------------------------------------------------ cubie helpers
function applyQuarter(cp, co, ep, eo, f) {
  const ncp = new Array(8);
  const nco = new Array(8);
  const nep = new Array(12);
  const neo = new Array(12);
  const cpf = CP[f], cof = CO[f], epf = EP[f], eof = EO[f];
  for (let i = 0; i < 8; i++) {
    ncp[i] = cp[cpf[i]];
    nco[i] = (co[cpf[i]] + cof[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    nep[i] = ep[epf[i]];
    neo[i] = (eo[epf[i]] + eof[i]) % 2;
  }
  return [ncp, nco, nep, neo];
}
// Apply move m (face*3+pow, pow 0/1/2 = quarter/half/counter) to cubie arrays.
export function applyMove(cp, co, ep, eo, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  let cur = [cp, co, ep, eo];
  for (let k = 0; k < times; k++) cur = applyQuarter(cur[0], cur[1], cur[2], cur[3], f);
  return cur;
}

// Facelet tables (task definition, kit cube.mjs header): corner facelets
// and edge facelets in Kociemba order, faces U,R,F,D,L,B.
const _f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [_f('U', 9), _f('R', 1), _f('F', 3)], [_f('U', 7), _f('F', 1), _f('L', 3)],
  [_f('U', 1), _f('L', 1), _f('B', 3)], [_f('U', 3), _f('B', 1), _f('R', 3)],
  [_f('D', 3), _f('F', 9), _f('R', 7)], [_f('D', 1), _f('L', 9), _f('F', 7)],
  [_f('D', 7), _f('B', 9), _f('L', 7)], [_f('D', 9), _f('R', 9), _f('B', 7)],
];
const EDGE_FACELET = [
  [_f('U', 6), _f('R', 2)], [_f('U', 8), _f('F', 2)], [_f('U', 4), _f('L', 2)], [_f('U', 2), _f('B', 2)],
  [_f('D', 6), _f('R', 8)], [_f('D', 2), _f('F', 8)], [_f('D', 4), _f('L', 8)], [_f('D', 8), _f('B', 8)],
  [_f('F', 6), _f('R', 4)], [_f('F', 4), _f('L', 6)], [_f('B', 6), _f('L', 4)], [_f('B', 4), _f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-letter facelet string into cubie arrays. Returns null if invalid.
// With requireCenters (default true) the centres must be U,R,F,D,L,B;
// with false any centre permutation is accepted (a reoriented cube).
export function faceletsToCubie(s, requireCenters = true) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  if (requireCenters) for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

export function cubieToFacelets(cp, co, ep, eo) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + co[i]) % 3]] = CORNER_COLOR[cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + eo[i]) % 2]] = EDGE_COLOR[ep[i]][n];
  return out.join('');
}

export function moveName(m) {
  return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
}

// ------------------------------------------------------------------ coordinates
// twist: base-3 of co[0..6]; flip: bits of eo[0..10].
export function twistOf(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + co[i];
  return v;
}
export function flipOf(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + eo[i];
  return v;
}
// FRtoBR: comb of positions holding edges 8..11, x24 + perm of those edges.
export function frtobrOf(ep) {
  const pos = [];
  const ord = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { pos.push(i); ord.push(ep[i] - 8); }
  return combIndex(pos, 4) * 24 + permIndex(ord, 4);
}
export function urftodlfOf(cp) {
  const pos = [];
  const ord = [];
  for (let i = 0; i < 8; i++) if (cp[i] <= 5) { pos.push(i); ord.push(cp[i]); }
  return combIndex(pos, 6) * 720 + permIndex(ord, 6);
}
export function urtoulOf(ep) {
  const pos = [];
  const ord = [];
  for (let i = 0; i < 12; i++) if (ep[i] <= 2) { pos.push(i); ord.push(ep[i]); }
  return combIndex(pos, 3) * 6 + permIndex(ord, 3);
}
export function ubtodfOf(ep) {
  const pos = [];
  const ord = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 3 && ep[i] <= 5) { pos.push(i); ord.push(ep[i] - 3); }
  return combIndex(pos, 3) * 6 + permIndex(ord, 3);
}
// URtoDF: edges 0..5 among positions 0..7 (valid once phase 1 is done).
export function urtodfOf(ep) {
  const pos = [];
  const ord = [];
  for (let i = 0; i < 8; i++) if (ep[i] <= 5) { pos.push(i); ord.push(ep[i]); }
  if (pos.length !== 6) return -1;
  return combIndex(pos, 6) * 720 + permIndex(ord, 6);
}
export function cornerParity(cp) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++;
  return s % 2;
}

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_URFTODLF = 20160;
const N_URTOUL = 1320;
const N_UBTODF = 1320;
const N_URTODF = 20160;
const N_SLICE = 495;
const N_SLICEPERM = 24;

// Decoders: coordinate value -> cubie arrays (don't-care pieces filled in order).
function setTwist(v) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = v % 3; v = (v / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co, ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
}
function setFlip(v) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = v % 2; v = (v / 2) | 0; sum += eo[i]; }
  eo[11] = (2 - (sum % 2)) % 2;
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo };
}
function setFrtobr(v) {
  const comb = (v / 24) | 0;
  const perm = v % 24;
  const pos = combUnrank(comb, 4, 12, new Array(4));
  const ord = permUnrank(perm, 4, new Array(4));
  const ep = new Array(12).fill(-1);
  for (let k = 0; k < 4; k++) ep[pos[k]] = ord[k] + 8;
  let next = 0;
  for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = next++;
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep, eo: new Array(12).fill(0) };
}
function setUrftodlf(v) {
  const comb = (v / 720) | 0;
  const perm = v % 720;
  const pos = combUnrank(comb, 6, 8, new Array(6));
  const ord = permUnrank(perm, 6, new Array(6));
  const cp = new Array(8).fill(-1);
  for (let k = 0; k < 6; k++) cp[pos[k]] = ord[k];
  let next = 6;
  for (let i = 0; i < 8; i++) if (cp[i] === -1) cp[i] = next++;
  return { cp, co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
}
function setUrtoul(v) {
  const comb = (v / 6) | 0;
  const perm = v % 6;
  const pos = combUnrank(comb, 3, 12, new Array(3));
  const ord = permUnrank(perm, 3, new Array(3));
  const ep = new Array(12).fill(-1);
  for (let k = 0; k < 3; k++) ep[pos[k]] = ord[k];
  let next = 3;
  for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = next++;
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep, eo: new Array(12).fill(0) };
}
function setUbtodf(v) {
  const comb = (v / 6) | 0;
  const perm = v % 6;
  const pos = combUnrank(comb, 3, 12, new Array(3));
  const ord = permUnrank(perm, 3, new Array(3));
  const ep = new Array(12).fill(-1);
  for (let k = 0; k < 3; k++) ep[pos[k]] = ord[k] + 3;
  let next = 0;
  for (let i = 0; i < 12; i++) if (ep[i] === -1) { while (next >= 3 && next <= 5) next++; ep[i] = next++; }
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep, eo: new Array(12).fill(0) };
}
function setUrtodf(v) {
  const comb = (v / 720) | 0;
  const perm = v % 720;
  const pos = combUnrank(comb, 6, 8, new Array(6));
  const ord = permUnrank(perm, 6, new Array(6));
  const ep = new Array(12).fill(-1);
  for (let k = 0; k < 6; k++) ep[pos[k]] = ord[k];
  let next = 6;
  for (let i = 0; i < 8; i++) if (ep[i] === -1) ep[i] = next++;
  for (let i = 8; i < 12; i++) ep[i] = i;
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep, eo: new Array(12).fill(0) };
}

// ------------------------------------------------------------------ tables
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const MOVE2_INDEX = new Int8Array(18).fill(-1);
MOVES2.forEach((m, i) => { MOVE2_INDEX[m] = i; });

// Allowed next moves after a move of face `last` (6 = none): no same face
// twice running, opposite faces only in the order U D, R L, F B.
function nextMoves(moves, last) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) out.push(m);
  }
  return out;
}
const NEXT1 = Array.from({ length: 7 }, (_, last) => nextMoves(Array.from({ length: 18 }, (_, m) => m), last));
const NEXT2 = Array.from({ length: 7 }, (_, last) => nextMoves(MOVES2, last));
const IS_P2 = new Uint8Array(18);
for (const m of MOVES2) IS_P2[m] = 1;

const T = {};
let tablesReady = false;

function buildMoveTable(size, setter, getter) {
  const table = new Int32Array(size * 18);
  for (let i = 0; i < size; i++) {
    const s = setter(i);
    for (let f = 0; f < 6; f++) {
      let cur = [s.cp, s.co, s.ep, s.eo];
      for (let p = 0; p < 3; p++) {
        cur = applyQuarter(cur[0], cur[1], cur[2], cur[3], f);
        table[i * 18 + f * 3 + p] = getter(cur[0], cur[1], cur[2], cur[3]);
      }
    }
  }
  return table;
}

function bfsPruning(size, moveCount, startIdx, nextFn) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[startIdx] = 0;
  queue[tail++] = startIdx;
  let maxd = 0;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur];
    if (d > maxd) maxd = d;
    for (let m = 0; m < moveCount; m++) {
      const nxt = nextFn(cur, m);
      if (nxt >= 0 && dist[nxt] === 255) {
        dist[nxt] = d + 1;
        queue[tail++] = nxt;
      }
    }
  }
  return { dist, maxd, filled: tail };
}

export function initTables() {
  if (tablesReady) return T;
  T.twistM = buildMoveTable(N_TWIST, setTwist, (cp, co) => twistOf(co));
  T.flipM = buildMoveTable(N_FLIP, setFlip, (cp, co, ep, eo) => flipOf(eo));
  T.frtobrM = buildMoveTable(N_FRTOBR, setFrtobr, (cp, co, ep) => frtobrOf(ep));
  T.urftodlfM = buildMoveTable(N_URFTODLF, setUrftodlf, (cp) => urftodlfOf(cp));
  T.urtoulM = buildMoveTable(N_URTOUL, setUrtoul, (cp, co, ep) => urtoulOf(ep));
  T.ubtodfM = buildMoveTable(N_UBTODF, setUbtodf, (cp, co, ep) => ubtodfOf(ep));
  // Slice combination moves, derived from the FRtoBR table (perm 0).
  T.sliceM = new Int32Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    for (let m = 0; m < 18; m++) T.sliceM[s * 18 + m] = (T.frtobrM[(s * 24) * 18 + m] / 24) | 0;
  }
  // URtoDF moves under phase-2 moves only.
  T.urtodfM2 = new Int32Array(N_URTODF * 10);
  for (let i = 0; i < N_URTODF; i++) {
    const s = setUrtodf(i);
    for (let mi = 0; mi < 10; mi++) {
      const cur = applyMove(s.cp, s.co, s.ep, s.eo, MOVES2[mi]);
      const v = urtodfOf(cur[2]);
      if (v < 0) throw new Error('URtoDF left the U/D layer');
      T.urtodfM2[i * 10 + mi] = v;
    }
  }
  // Slice permutation moves under phase-2 moves (comb 494 = positions 8..11).
  T.slicePermM2 = new Int32Array(N_SLICEPERM * 10);
  for (let p = 0; p < N_SLICEPERM; p++) {
    const fr = 494 * 24 + p;
    for (let mi = 0; mi < 10; mi++) {
      const v = T.frtobrM[fr * 18 + MOVES2[mi]];
      if (((v / 24) | 0) !== 494) throw new Error('slice left the slice');
      T.slicePermM2[p * 10 + mi] = v % 24;
    }
  }
  // Merge table: (URtoUL, UBtoDF) both < 336 -> URtoDF index.
  T.merge = new Int32Array(336 * 336).fill(-1);
  for (let x = 0; x < 336; x++) {
    const a = setUrtoul(x);
    for (let y = 0; y < 336; y++) {
      const b = setUbtodf(y);
      const ep = new Array(12).fill(-1);
      let ok = true;
      for (let i = 0; i < 12; i++) {
        if (a.ep[i] <= 2) ep[i] = a.ep[i];
        if (b.ep[i] >= 3 && b.ep[i] <= 5) {
          if (ep[i] !== -1) { ok = false; break; }
          ep[i] = b.ep[i];
        }
      }
      if (!ok) continue;
      // The six edges must all sit in U/D-layer positions 0..7.
      for (let i = 8; i < 12; i++) if (ep[i] >= 0 && ep[i] <= 5) { ok = false; break; }
      if (!ok) continue;
      // Complete the array (remaining slots take edges 6..11 in order) so
      // urtodfOf sees a full edge permutation; it only reads positions 0..7.
      let next = 6;
      for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = next++;
      T.merge[x * 336 + y] = urtodfOf(ep);
    }
  }
  // Pruning tables (queue BFS from the solved state).
  const st = bfsPruning(N_TWIST * N_SLICE, 18, 494, (cur, m) => {
    const tw = (cur / N_SLICE) | 0;
    const sl = cur % N_SLICE;
    return T.twistM[tw * 18 + m] * N_SLICE + T.sliceM[sl * 18 + m];
  });
  T.sliceTwist = st.dist;
  const sf = bfsPruning(N_FLIP * N_SLICE, 18, 494, (cur, m) => {
    const fl = (cur / N_SLICE) | 0;
    const sl = cur % N_SLICE;
    return T.flipM[fl * 18 + m] * N_SLICE + T.sliceM[sl * 18 + m];
  });
  T.sliceFlip = sf.dist;
  const pc = bfsPruning(N_URFTODLF * N_SLICEPERM * 2, 10, 0, (cur, mi) => {
    const par = cur % 2;
    const rest = (cur / 2) | 0;
    const sl = rest % N_SLICEPERM;
    const c = (rest / N_SLICEPERM) | 0;
    const m = MOVES2[mi];
    const c2 = T.urftodlfM[c * 18 + m];
    const s2 = T.slicePermM2[sl * 10 + mi];
    const p2 = par ^ (m % 3 !== 1 ? 1 : 0);
    return (c2 * N_SLICEPERM + s2) * 2 + p2;
  });
  T.sliceCorner = pc.dist;
  const pe = bfsPruning(N_URTODF * N_SLICEPERM * 2, 10, 0, (cur, mi) => {
    const par = cur % 2;
    const rest = (cur / 2) | 0;
    const sl = rest % N_SLICEPERM;
    const e = (rest / N_SLICEPERM) | 0;
    const m = MOVES2[mi];
    const e2 = T.urtodfM2[e * 10 + mi];
    const s2 = T.slicePermM2[sl * 10 + mi];
    const p2 = par ^ (m % 3 !== 1 ? 1 : 0);
    return (e2 * N_SLICEPERM + s2) * 2 + p2;
  });
  T.sliceEdge = pe.dist;
  T.pruneMax = { sliceTwist: st.maxd, sliceFlip: sf.maxd, sliceCorner: pc.maxd, sliceEdge: pe.maxd, filled: [st.filled, sf.filled, pc.filled, pe.filled] };
  tablesReady = true;
  return T;
}

// ------------------------------------------------------------------ reorientation
// A different two-phase axis (which faces play U/D) is reached by
// RELABELLING faces with a rotation sigma: rotate the cube's facelets by
// sigma's position permutation AND rename every colour by sigma. The two
// steps together are an automorphism of the cube group: valid states map
// to valid states (parity preserved, centres stay U,R,F,D,L,B), and a
// solution of the relabelled cube, with each move's face mapped back
// through sigma^-1, solves the original cube.
// (Either step alone is WRONG: rotating positions alone permutes the
// centres and yields mismatched corner/edge parity; renaming colours
// alone keeps the facelet grid of the wrong frame.)
//
// 3D facelet geometry (kit net: U up for R/F/L/B, F at the bottom of U's
// picture and at the top of D's). Facelet (face, r, c) -> (x, y, z).
function faceletXYZ(face, r, c) {
  switch (face) {
    case 'U': return [c - 1, 1, r - 1];
    case 'D': return [c - 1, -1, 1 - r];
    case 'F': return [c - 1, 1 - r, 1];
    case 'B': return [1 - c, 1 - r, -1];
    case 'R': return [1, 1 - r, 1 - c];
    case 'L': return [-1, 1 - r, c - 1];
    default: throw new Error('bad face');
  }
}
function faceNormal(face) {
  return { U: [0, 1, 0], D: [0, -1, 0], F: [0, 0, 1], B: [0, 0, -1], R: [1, 0, 0], L: [-1, 0, 0] }[face];
}
// The facelet permutation of a rotation given as a function on (x, y, z).
function rotationPerm(rot) {
  const byKey = new Map();
  const list = [];
  for (let f = 0; f < 6; f++) {
    for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
      const [x, y, z] = faceletXYZ(FACES[f], r, c);
      const n = faceNormal(FACES[f]);
      const idx = f * 9 + r * 3 + c;
      list.push({ idx, x, y, z, n });
      byKey.set(`${x},${y},${z}|${n[0]},${n[1]},${n[2]}`, idx);
    }
  }
  const perm = new Array(54);
  for (const fl of list) {
    const [x2, y2, z2] = rot(fl.x, fl.y, fl.z);
    const [nx2, ny2, nz2] = rot(fl.n[0], fl.n[1], fl.n[2]);
    const j = byKey.get(`${x2},${y2},${z2}|${nx2},${ny2},${nz2}`);
    if (j === undefined) throw new Error('rotation does not map facelets to facelets');
    perm[fl.idx] = j;
  }
  return perm;
}
// Face map of a rotation: map[oldFace] = newFace (where the face moves to).
function rotationFaceMap(rot) {
  const map = new Array(6);
  for (let f = 0; f < 6; f++) {
    const n = faceNormal(FACES[f]);
    const [nx, ny, nz] = rot(n[0], n[1], n[2]);
    const g = [0, 1, 2, 3, 4, 5].find((k) => {
      const m = faceNormal(FACES[k]);
      return m[0] === nx && m[1] === ny && m[2] === nz;
    });
    map[f] = g;
  }
  return map;
}
export const ROTATIONS = [
  { name: 'UD', rot: (x, y, z) => [x, y, z] },
  { name: 'FB', rot: (x, y, z) => [x, -z, y] }, // new U/D = old B/F axis
  { name: 'RL', rot: (x, y, z) => [-y, x, z] }, // new U/D = old R/L axis
].map((r) => {
  const perm = rotationPerm(r.rot);
  const faceMap = rotationFaceMap(r.rot);
  const invFaceMap = new Array(6);
  for (let f = 0; f < 6; f++) invFaceMap[faceMap[f]] = f;
  return { name: r.name, perm, faceMap, invFaceMap };
});
// Relabel a facelet string: sticker i moves to perm[i] and its colour is
// renamed by the face map.
export function relabelFacelets(s, rot) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[rot.perm[i]] = FACES[rot.faceMap[FACES.indexOf(s[i])]];
  return out.join('');
}
export function unlabelMoves(moves, rot) {
  return moves.map((m) => rot.invFaceMap[(m / 3) | 0] * 3 + (m % 3));
}

// Solve a cube trying several orientations (different UD axes), each
// direct and (unless already at par) via its inverse. Fixed node budget
// per attempt, so the result is deterministic.
export function solveMulti(facelets, budgetPerAttempt, par, rotations = ROTATIONS, useInverse = true) {
  let best = null;
  let usedNodes = 0;
  for (const rot of rotations) {
    if (best && best.length <= par) break;
    const rf = rot.name === 'UD' ? facelets : relabelFacelets(facelets, rot);
    const c = faceletsToCubie(rf);
    if (!c) continue;
    const r1 = solveCube(c.cp, c.co, c.ep, c.eo, budgetPerAttempt, 22);
    usedNodes += r1.nodes;
    if (r1.moves) {
      const back = unlabelMoves(r1.moves, rot);
      if (!best || back.length < best.length) best = back;
    }
    if (useInverse && (!best || best.length > par)) {
      const inv = invertCubie(c.cp, c.co, c.ep, c.eo);
      const r2 = solveCube(inv.cp, inv.co, inv.ep, inv.eo, budgetPerAttempt, 22);
      usedNodes += r2.nodes;
      if (r2.moves) {
        const back = unlabelMoves(invertMoves(r2.moves), rot);
        if (!best || back.length < best.length) best = back;
      }
    }
  }
  if (!best) {
    const c = faceletsToCubie(facelets);
    if (c) {
      const r3 = solveCube(c.cp, c.co, c.ep, c.eo, Math.max(50000, budgetPerAttempt >> 2), 26);
      usedNodes += r3.nodes;
      if (r3.moves) best = r3.moves;
    }
  }
  return { moves: best, nodes: usedNodes };
}

// ------------------------------------------------------------------ search
// Solve one cube (cubie arrays) with a fixed node budget. Returns the
// move list (array of move numbers) or null when nothing fits maxLen.
export function solveCube(cp, co, ep, eo, nodeBudget, maxLen = 22) {
  initTables();
  const flip0 = flipOf(eo);
  const twist0 = twistOf(co);
  const frtobr0 = frtobrOf(ep);
  const urftodlf0 = urftodlfOf(cp);
  const urtoul0 = urtoulOf(ep);
  const ubtodf0 = ubtodfOf(ep);
  const parity0 = cornerParity(cp);

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLen + 1;
  let spent = 0;
  let stop = false;

  const dist1 = (flip, twist, frtobr) => {
    const slice = (frtobr / 24) | 0;
    const a = T.sliceFlip[flip * N_SLICE + slice];
    const b = T.sliceTwist[twist * N_SLICE + slice];
    return a > b ? a : b;
  };
  const dist2 = (urtodf, urftodlf, slicePerm, parity) => {
    const a = T.sliceEdge[(urtodf * N_SLICEPERM + slicePerm) * 2 + parity];
    const b = T.sliceCorner[(urftodlf * N_SLICEPERM + slicePerm) * 2 + parity];
    return a > b ? a : b;
  };

  function phase2(depth, togo, urtodf, urftodlf, slicePerm, parity, last) {
    if (++spent > nodeBudget) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, slicePerm, parity) === 0;
    if (dist2(urtodf, urftodlf, slicePerm, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const mi = MOVE2_INDEX[m];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1,
        T.urtodfM2[urtodf * 10 + mi],
        T.urftodlfM[urftodlf * 18 + m],
        T.slicePermM2[slicePerm * 10 + mi],
        parity ^ (m % 3 !== 1 ? 1 : 0),
        (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.urftodlfM[urftodlf * 18 + m];
      frtobr = T.frtobrM[frtobr * 18 + m];
      parity ^= (m % 3 !== 1 ? 1 : 0);
      urtoul = T.urtoulM[urtoul * 18 + m];
      ubtodf = T.ubtodfM[ubtodf * 18 + m];
    }
    if (urtoul >= 336 || ubtodf >= 336) return; // cannot happen at a real phase-1 end
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    if (urtodf < 0) return;
    const slicePerm = frtobr % 24;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, slicePerm, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, slicePerm, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, frtobr, last) {
    if (++spent > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, frtobr) === 0 && (depth === 0 || !IS_P2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, frtobr) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1,
        T.flipM[flip * 18 + m],
        T.twistM[twist * 18 + m],
        T.frtobrM[frtobr * 18 + m],
        (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, frtobr0, 6);
  return { moves: best, nodes: spent };
}

// Inverse of a cubie state (exact, no geometry needed).
export function invertCubie(cp, co, ep, eo) {
  const icp = new Array(8);
  const ico = new Array(8);
  const iep = new Array(12);
  const ieo = new Array(12);
  for (let i = 0; i < 8; i++) { icp[cp[i]] = i; ico[cp[i]] = (3 - co[i]) % 3; }
  for (let i = 0; i < 12; i++) { iep[ep[i]] = i; ieo[ep[i]] = eo[i]; }
  return { cp: icp, co: ico, ep: iep, eo: ieo };
}
const INV_POW = [2, 1, 0];
// Invert a move list: reverse order, invert each move.
export function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = ((m / 3) | 0) * 3 + INV_POW[m % 3];
  }
  return out;
}

// Solve a cube, trying the cube itself and its inverse (the inverse often
// takes a different, shorter two-phase route). Budgets are fixed node
// counts, so the result is deterministic. The inverse attempt is skipped
// when the direct attempt already reaches par (max points).
export function solveBoth(cp, co, ep, eo, nodeBudget, par) {
  const direct = solveCube(cp, co, ep, eo, nodeBudget, 22);
  let best = direct.moves;
  let usedNodes = direct.nodes;
  if (!best || best.length > par) {
    const inv = invertCubie(cp, co, ep, eo);
    const r2 = solveCube(inv.cp, inv.co, inv.ep, inv.eo, nodeBudget, 22);
    usedNodes += r2.nodes;
    if (r2.moves) {
      const back = invertMoves(r2.moves);
      if (!best || back.length < best.length) best = back;
    }
  }
  if (!best) {
    // Emergency: allow longer solutions with a small extra budget.
    const r3 = solveCube(cp, co, ep, eo, Math.max(50000, nodeBudget >> 2), 26);
    usedNodes += r3.nodes;
    if (r3.moves) best = r3.moves;
  }
  return { moves: best, nodes: usedNodes };
}

// ------------------------------------------------------------------ driver
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Fixed work budget per search attempt (nodes, not time): 6 attempts per
// cube at most (3 orientations x direct/inverse) = 24M nodes per cube.
// The scramble length is not shown, so par is unknown; 14 is the smallest
// possible par, so attempts are only skipped once a 14-move (max-points
// for every par) solution is found.
const NODES_PER_ATTEMPT = 3000000;
const PAR_FLOOR = 14;

initTables();
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const { moves } = solveMulti(facelets, NODES_PER_ATTEMPT, PAR_FLOOR);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
