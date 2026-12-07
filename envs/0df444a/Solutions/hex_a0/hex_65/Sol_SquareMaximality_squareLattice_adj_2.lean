-- Prove2me | solution 2 for SquareMaximality.squareLattice_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:50:36.468873+00:00
-- url     : https://prove2.me/submissions/e7df29e7-f0b2-4b1b-8872-075f37aeca9a

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution (p q : Point) :
    squareLattice.Adj p q ↔ manhattanDist p q = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
