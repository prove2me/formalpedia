-- Prove2me | solution 1 for APFPaper5.K1.Foundation.atomTable_triangle
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T22:01:25.804991+00:00
-- url     : https://prove2.me/submissions/f2eed8f2-5b97-4fe9-8cb4-8101126ea25f

import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
universe uI uW

theorem solution {ι : Type uI} {W : Type uW} [Fintype W] (w : W → ℝ)
    (hw : ∀ a, 0 ≤ w a) (mark : ι → W → Bool) (i j k : ι) :
    atomTable w mark i j + atomTable w mark i k - atomTable w mark j k ≤ atomTable w mark i i := by
  unfold atomTable
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have h := hw a
  cases mark i a <;> cases mark j a <;> cases mark k a
  all_goals simp [ind]
  all_goals linarith
