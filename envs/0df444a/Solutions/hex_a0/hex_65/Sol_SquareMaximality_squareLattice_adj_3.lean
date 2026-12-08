-- Prove2me | solution 3 for SquareMaximality.squareLattice_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:01:29.991841+00:00
-- url     : https://prove2.me/submissions/cf12e502-cfaa-41c9-98a1-f699b3eedf42

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution (p q : Point) :
    squareLattice.Adj p q ↔ manhattanDist p q = 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold squareLattice.Adj; try unfold manhattanDist; first | tauto | simp_all | grind | aesop)
