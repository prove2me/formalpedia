-- Prove2me | solution 3 for SquareMaximality.Boundary.faceGraph_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:02:56.436421+00:00
-- url     : https://prove2.me/submissions/40281324-911f-482a-bcab-78815fa1261a

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
theorem solution {U : Finset LatticePoint}
    (z w : {p // p ∈ U}) :
    (faceGraph U).Adj z w ↔ natManhattanDist z.1 w.1 = 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold faceGraph; try unfold Adj; try unfold natManhattanDist; first | tauto | simp_all | grind | aesop)
