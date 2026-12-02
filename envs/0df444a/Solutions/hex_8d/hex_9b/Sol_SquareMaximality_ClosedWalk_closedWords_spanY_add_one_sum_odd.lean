-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.closedWords_spanY_add_one_sum_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:41:20.261824+00:00
-- url     : https://prove2.me/submissions/95bc512f-a14e-4153-b180-307faa7c4fbd

import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Theorems.hex_21.hex_bc.Thm_SquareMaximality_ClosedWalk_closedWords_spanY_add_one_sum_eq_spanX
import Theorems.hex_36.hex_b9.Thm_SquareMaximality_ClosedWalk_closedWords_spanX_add_one_sum_odd


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    ∑ ω ∈ closedWords (2 * a + 1), (spanY ω + 1) = 0 := by
  rw [closedWords_spanY_add_one_sum_eq_spanX,
    closedWords_spanX_add_one_sum_odd]
end SquareMaximality.ClosedWalk
