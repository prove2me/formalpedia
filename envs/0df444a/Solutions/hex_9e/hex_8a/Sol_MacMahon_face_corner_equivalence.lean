-- Prove2me | solution 1 for MacMahon.face_corner_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:30:05.637618+00:00
-- url     : https://prove2.me/submissions/a45a6870-5b22-4a67-a6e3-ba0410a0ffd7

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry

set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon
namespace MacMahon

private def slotNorm {α : Type} (k : Slot) (t : α × α × α) : α × α × α :=
  if k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6 then t else (t.1, t.2.2, t.2.1)

private def rotFace (p : Pair) (k : Slot) (r : Fin 24) : Fin 7 × Fin 7 × Fin 7 :=
  slotNorm k (faceColours p.1 p.2 (rotations r (exposedFaces k 0)),
    faceColours p.1 p.2 (rotations r (exposedFaces k 1)),
    faceColours p.1 p.2 (rotations r (exposedFaces k 2)))

private def rotFace0 (p : Pair) (r : Fin 24) : Fin 7 × Fin 7 × Fin 7 :=
  (faceColours p.1 p.2 (rotations r (exposedFaces 0 0)),
   faceColours p.1 p.2 (rotations r (exposedFaces 0 1)),
   faceColours p.1 p.2 (rotations r (exposedFaces 0 2)))

private def targetFace (i j : Label) (k : Slot) : Fin 7 × Fin 7 × Fin 7 :=
  slotNorm k (faceColours i j (exposedFaces k 0),
    faceColours i j (exposedFaces k 1),
    faceColours i j (exposedFaces k 2))

private def cycStep (t : Fin 7 × Fin 7 × Fin 7) : Fin 7 × Fin 7 × Fin 7 := (t.2.1, t.2.2, t.1)

private def cycApply (s : Fin 3) (t : Fin 7 × Fin 7 × Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  match s with
  | 0 => t
  | 1 => cycStep t
  | 2 => cycStep (cycStep t)

private def lt3 (a b : Fin 7 × Fin 7 × Fin 7) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

private def min3 (a b : Fin 7 × Fin 7 × Fin 7) : Fin 7 × Fin 7 × Fin 7 := if lt3 a b then a else b

private def cycMin (t : Fin 7 × Fin 7 × Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  min3 t (min3 (cycStep t) (cycStep (cycStep t)))

private def slotTo0 : Slot → Fin 24 → Fin 24 := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], ![3, 2, 0, 1, 6, 7, 5, 4, 10, 11, 9, 8, 15, 14, 12, 13, 19, 18, 16, 17, 22, 23, 21, 20], ![2, 3, 1, 0, 7, 6, 4, 5, 11, 10, 8, 9, 14, 15, 13, 12, 18, 19, 17, 16, 23, 22, 20, 21], ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22], ![6, 7, 5, 4, 3, 2, 0, 1, 15, 14, 12, 13, 10, 11, 9, 8, 22, 23, 21, 20, 19, 18, 16, 17], ![4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 20, 21, 22, 23, 16, 17, 18, 19], ![5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10, 21, 20, 23, 22, 17, 16, 19, 18], ![7, 6, 4, 5, 2, 3, 1, 0, 14, 15, 13, 12, 11, 10, 8, 9, 23, 22, 20, 21, 18, 19, 17, 16]]
private def slotFrom0 : Slot → Fin 24 → Fin 24 := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], ![2, 3, 1, 0, 7, 6, 4, 5, 11, 10, 8, 9, 14, 15, 13, 12, 18, 19, 17, 16, 23, 22, 20, 21], ![3, 2, 0, 1, 6, 7, 5, 4, 10, 11, 9, 8, 15, 14, 12, 13, 19, 18, 16, 17, 22, 23, 21, 20], ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22], ![6, 7, 5, 4, 3, 2, 0, 1, 15, 14, 12, 13, 10, 11, 9, 8, 22, 23, 21, 20, 19, 18, 16, 17], ![4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 20, 21, 22, 23, 16, 17, 18, 19], ![5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10, 21, 20, 23, 22, 17, 16, 19, 18], ![7, 6, 4, 5, 2, 3, 1, 0, 14, 15, 13, 12, 11, 10, 8, 9, 23, 22, 20, 21, 18, 19, 17, 16]]
private def cycR : Fin 24 → Fin 24 := ![10, 15, 19, 22, 11, 14, 18, 23, 3, 6, 16, 21, 2, 7, 17, 20, 0, 5, 9, 12, 1, 4, 8, 13]
private def cornerTriple : Corner → Fin 7 × Fin 7 × Fin 7 := ![(1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 2), (1, 3, 4), (1, 3, 5), (1, 3, 6), (1, 4, 2), (1, 4, 3), (1, 4, 5), (1, 4, 6), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 6), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 6, 5), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 4, 3), (2, 4, 5), (2, 4, 6), (2, 5, 3), (2, 5, 4), (2, 5, 6), (2, 6, 3), (2, 6, 4), (2, 6, 5), (3, 4, 5), (3, 4, 6), (3, 5, 4), (3, 5, 6), (3, 6, 4), (3, 6, 5), (4, 5, 6), (4, 6, 5)]
private def shiftOf : Label → Label → Slot → Fin 3 := ![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 1, 1, 1], ![0, 0, 0, 0, 2, 1, 1, 2], ![0, 0, 0, 0, 2, 1, 2, 0], ![0, 0, 0, 0, 2, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 2, 1, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 1, 2, 1], ![0, 0, 0, 0, 2, 1, 1, 2], ![0, 0, 0, 0, 2, 1, 0, 0]], ![![0, 0, 0, 0, 2, 1, 1, 2], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 1, 0, 0], ![0, 0, 0, 0, 2, 1, 2, 1], ![0, 0, 0, 0, 2, 1, 0, 1]], ![![0, 0, 0, 0, 2, 1, 0, 1], ![0, 0, 0, 0, 2, 1, 2, 1], ![0, 0, 0, 0, 2, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 1, 1, 2]], ![![0, 0, 0, 0, 2, 1, 0, 0], ![0, 0, 0, 0, 2, 1, 1, 2], ![0, 0, 0, 0, 2, 1, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 1, 2, 2]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 1, 0, 0], ![0, 0, 0, 0, 2, 1, 2, 0], ![0, 0, 0, 0, 2, 1, 1, 2], ![0, 0, 0, 0, 2, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0]]]
private def witR : Label → Label → Corner → Fin 24 := ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 11, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 14], ![0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 9, 0, 0, 0, 14, 13, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0, 11, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 7, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 3, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 5, 0, 0, 7, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 4, 0, 5, 0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 11, 0, 0, 17, 0, 0, 0, 13, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 4, 0, 0, 0, 7, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 23, 0, 0, 0, 17], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 9, 0, 11, 0, 0, 0, 0, 13, 0, 0, 0, 14, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 9, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 5, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 9, 0, 0, 14, 0, 0, 0, 13, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 4, 6, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 11, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 23], ![0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 11, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 5, 0]], ![![0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 11, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 5], ![0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 17, 23, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 9, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 1, 0, 4, 0, 6, 0, 0, 0, 0, 7, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 11, 14, 0, 0, 13, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 9, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 5, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 11, 0, 0, 13, 14, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 11, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 17, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 4, 0, 0, 0, 0, 7, 6, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 9, 0, 0, 0, 0, 0, 0, 17, 0, 0, 13]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 5, 0, 7, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 1, 9, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 7, 5, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 11, 0, 17, 0, 0, 0, 0, 0, 0, 7], ![0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 9, 0, 0, 0, 0, 0, 13, 0, 0, 14, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 23, 0, 0, 0, 0, 14, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]

private def toCorner (t : Fin 7 × Fin 7 × Fin 7) : Corner :=
  match t with
  | (1, 2, 3) => 0
  | (1, 2, 4) => 1
  | (1, 2, 5) => 2
  | (1, 2, 6) => 3
  | (1, 3, 2) => 4
  | (1, 3, 4) => 5
  | (1, 3, 5) => 6
  | (1, 3, 6) => 7
  | (1, 4, 2) => 8
  | (1, 4, 3) => 9
  | (1, 4, 5) => 10
  | (1, 4, 6) => 11
  | (1, 5, 2) => 12
  | (1, 5, 3) => 13
  | (1, 5, 4) => 14
  | (1, 5, 6) => 15
  | (1, 6, 2) => 16
  | (1, 6, 3) => 17
  | (1, 6, 4) => 18
  | (1, 6, 5) => 19
  | (2, 3, 4) => 20
  | (2, 3, 5) => 21
  | (2, 3, 6) => 22
  | (2, 4, 3) => 23
  | (2, 4, 5) => 24
  | (2, 4, 6) => 25
  | (2, 5, 3) => 26
  | (2, 5, 4) => 27
  | (2, 5, 6) => 28
  | (2, 6, 3) => 29
  | (2, 6, 4) => 30
  | (2, 6, 5) => 31
  | (3, 4, 5) => 32
  | (3, 4, 6) => 33
  | (3, 5, 4) => 34
  | (3, 5, 6) => 35
  | (3, 6, 4) => 36
  | (3, 6, 5) => 37
  | (4, 5, 6) => 38
  | (4, 6, 5) => 39
  | _ => 0

private lemma slotNorm_inj {α : Type} (k : Slot) (x y : α × α × α) :
    slotNorm k x = slotNorm k y ↔ x = y := by
  unfold slotNorm
  split_ifs
  · rfl
  · constructor
    · intro h
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.2, h.2.1⟩
    · intro h; rw [h]

private lemma faceFits_iff_rotFace (i j : Label) (p : Pair) (k : Slot) (r : Fin 24) :
    FaceFits (i, j) p k r ↔ rotFace p k r = targetFace i j k := by
  unfold FaceFits rotFace targetFace
  rw [slotNorm_inj, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ f
    fin_cases f
    · exact h0
    · exact h1
    · exact h2

private lemma rot_slotTo0 : ∀ k : Slot, ∀ r : Fin 24,
    slotNorm k (rotations r (exposedFaces k 0), rotations r (exposedFaces k 1), rotations r (exposedFaces k 2)) =
    (rotations (slotTo0 k r) (exposedFaces 0 0), rotations (slotTo0 k r) (exposedFaces 0 1), rotations (slotTo0 k r) (exposedFaces 0 2)) := by
  decide

private lemma rot_slotFrom0 : ∀ k : Slot, ∀ r : Fin 24,
    slotNorm k (rotations (slotFrom0 k r) (exposedFaces k 0), rotations (slotFrom0 k r) (exposedFaces k 1), rotations (slotFrom0 k r) (exposedFaces k 2)) =
    (rotations r (exposedFaces 0 0), rotations r (exposedFaces 0 1), rotations r (exposedFaces 0 2)) := by
  decide

private lemma slotNorm_map {α β : Type} (f : α → β) (k : Slot) (a b c : α) :
    slotNorm k (f a, f b, f c) = (let t := slotNorm k (a, b, c); (f t.1, f t.2.1, f t.2.2)) := by
  unfold slotNorm
  split_ifs <;> rfl

private lemma exists_rotFace_iff (p : Pair) (k : Slot) (t : Fin 7 × Fin 7 × Fin 7) :
    (∃ r : Fin 24, rotFace p k r = t) ↔ (∃ r : Fin 24, rotFace0 p r = t) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨slotTo0 k r, ?_⟩
    have h1 := rot_slotTo0 k r
    unfold rotFace at hr
    rw [slotNorm_map (faceColours p.1 p.2), h1] at hr
    exact hr
  · rintro ⟨r, hr⟩
    refine ⟨slotFrom0 k r, ?_⟩
    have h1 := rot_slotFrom0 k r
    unfold rotFace
    rw [slotNorm_map (faceColours p.1 p.2), h1]
    exact hr

private lemma rot_cycR : ∀ r : Fin 24,
    (rotations (cycR r) (exposedFaces 0 0), rotations (cycR r) (exposedFaces 0 1), rotations (cycR r) (exposedFaces 0 2)) =
    (rotations r (exposedFaces 0 1), rotations r (exposedFaces 0 2), rotations r (exposedFaces 0 0)) := by
  decide

private lemma rotFace0_cycR (p : Pair) (r : Fin 24) :
    rotFace0 p (cycR r) = cycStep (rotFace0 p r) := by
  have h := rot_cycR r
  simp only [Prod.mk.injEq] at h
  unfold rotFace0 cycStep
  rw [h.1, h.2.1, h.2.2]

private lemma exists_rotFace0_cycStep (p : Pair) (t : Fin 7 × Fin 7 × Fin 7) :
    (∃ r : Fin 24, rotFace0 p r = t) ↔ (∃ r : Fin 24, rotFace0 p r = cycStep t) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨cycR r, by rw [rotFace0_cycR, hr]⟩
  · rintro ⟨r, hr⟩
    refine ⟨cycR (cycR r), ?_⟩
    rw [rotFace0_cycR, rotFace0_cycR, hr]
    rcases t with ⟨a, b, c⟩
    rfl

private lemma exists_rotFace0_cycApply (p : Pair) (s : Fin 3) (t : Fin 7 × Fin 7 × Fin 7) :
    (∃ r : Fin 24, rotFace0 p r = t) ↔ (∃ r : Fin 24, rotFace0 p r = cycApply s t) := by
  fin_cases s
  · rfl
  · exact exists_rotFace0_cycStep p t
  · exact (exists_rotFace0_cycStep p t).trans (exists_rotFace0_cycStep p (cycStep t))

private lemma h_target : ∀ i j : Label, i ≠ j → ∀ k : Slot,
    cycApply (shiftOf i j k) (targetFace i j k) = cornerTriple (cornerAt i j k) := by
  decide

private lemma h_diag_list : ∀ a : Label, cornerList a a = [] := by decide
private lemma h_diag_col : ∀ a : Label, ∀ r : Fin 24, (rotFace0 (a, a) r).1 = 0 := by decide
private lemma h_ct_ne0 : ∀ c : Corner, (cornerTriple c).1 ≠ 0 := by decide

private lemma h_fwd : ∀ a b : Label, a ≠ b → ∀ c : Corner,
    c ∈ cornerList a b → rotFace0 (a, b) (witR a b c) = cornerTriple c := by
  decide +kernel

private lemma h_bwd_inv : ∀ c : Corner, toCorner (cycMin (cornerTriple c)) = c := by
  decide

private lemma h_bwd_mem : ∀ a b : Label, a ≠ b → ∀ r : Fin 24,
    toCorner (cycMin (rotFace0 (a, b) r)) ∈ cornerList a b := by
  decide +kernel

private lemma corner_iff (p : Pair) (c : Corner) :
    HasCorner p c ↔ ∃ r : Fin 24, rotFace0 p r = cornerTriple c := by
  rcases p with ⟨a, b⟩
  by_cases hab : a = b
  · subst hab
    constructor
    · intro h
      unfold HasCorner at h
      rw [h_diag_list] at h
      exact absurd h (List.not_mem_nil)
    · rintro ⟨r, hr⟩
      have h1 : (rotFace0 (a, a) r).1 = (cornerTriple c).1 := congrArg Prod.fst hr
      rw [h_diag_col] at h1
      exact absurd h1.symm (h_ct_ne0 c)
  · constructor
    · intro h
      exact ⟨witR a b c, h_fwd a b hab c h⟩
    · rintro ⟨r, hr⟩
      have hmem := h_bwd_mem a b hab r
      rw [hr, h_bwd_inv] at hmem
      exact hmem

theorem _root_.solution : ∀ i j : Label, i ≠ j → ∀ p : Pair, ∀ k : Slot,
    HasCorner p (cornerAt i j k) ↔ ∃ r : Fin 24, FaceFits (i,j) p k r := by
  intro i j hij p k
  rw [corner_iff p (cornerAt i j k), ← h_target i j hij k,
    ← exists_rotFace0_cycApply p (shiftOf i j k) (targetFace i j k),
    ← exists_rotFace_iff p k (targetFace i j k)]
  exact exists_congr (fun r => (faceFits_iff_rotFace i j p k r).symm)

end MacMahon
