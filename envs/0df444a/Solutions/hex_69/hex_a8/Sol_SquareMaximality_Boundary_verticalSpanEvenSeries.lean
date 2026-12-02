-- Prove2me | solution 1 for SquareMaximality.Boundary.verticalSpanEvenSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:41:39.336061+00:00
-- url     : https://prove2.me/submissions/19610881-7c60-4aa3-8f1f-a58e7a67ff84

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Theorems.hex_1c.hex_7d.Thm_SquareMaximality_Boundary_horizontalSpanEvenSeries
import Theorems.hex_21.hex_bc.Thm_SquareMaximality_ClosedWalk_closedWords_spanY_add_one_sum_eq_spanX


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution :
    (∑' a : ℕ,
      ((∑ ω ∈ closedWords (2 * (a + 1)), (spanY ω + 1) : ℕ) : ℝ) /
        ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))) =
      Real.log (4 / (1 + Real.sqrt 2)) := by
  calc
    (∑' a : ℕ,
        ((∑ ω ∈ closedWords (2 * (a + 1)), (spanY ω + 1) : ℕ) : ℝ) /
          ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))) =
        ∑' a : ℕ,
          ((∑ ω ∈ closedWords (2 * (a + 1)), (spanX ω + 1) : ℕ) : ℝ) /
            ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1))) := by
      apply tsum_congr
      intro a
      rw [closedWords_spanY_add_one_sum_eq_spanX]
    _ = Real.log (4 / (1 + Real.sqrt 2)) := horizontalSpanEvenSeries
end SquareMaximality.Boundary
