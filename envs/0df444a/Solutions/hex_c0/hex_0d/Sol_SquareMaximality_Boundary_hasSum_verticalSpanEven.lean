-- Prove2me | solution 1 for SquareMaximality.Boundary.hasSum_verticalSpanEven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:42:32.643683+00:00
-- url     : https://prove2.me/submissions/a08109ee-9ef3-4f36-8024-6006fe10dc18

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Theorems.hex_93.hex_27.Thm_SquareMaximality_Boundary_hasSum_horizontalSpanEven
import Theorems.hex_21.hex_bc.Thm_SquareMaximality_ClosedWalk_closedWords_spanY_add_one_sum_eq_spanX


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution :
    HasSum
      (fun a : ℕ =>
        ((∑ ω ∈ closedWords (2 * (a + 1)), (spanY ω + 1) : ℕ) : ℝ) /
          ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1))))
      (Real.log (4 / (1 + Real.sqrt 2))) := by
  refine HasSum.congr_fun hasSum_horizontalSpanEven ?_
  intro a
  rw [closedWords_spanY_add_one_sum_eq_spanX]
end SquareMaximality.Boundary
