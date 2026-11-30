-- Prove2me | solution 1 for GlobalTheory.T.smooth_bounded_gradient_on_half_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:12:18.122115+00:00
-- url     : https://prove2.me/submissions/f0a04f8b-2df5-4548-b8a4-0efb024753bf

import Mathlib
import Definitions.hex_a6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBall
import Mathlib
import Definitions.hex_42.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBallStatement
import Theorems.hex_d2.hex_a5.Thm_GlobalTheory_smooth_polydisc_value_fderiv_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} (f : (Fin e → ℂ) → ℝ), ContDiffOn ℝ ∞ f (Metric.ball (0 : Fin e → ℂ) 1) → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.closedBall (0 : Fin e → ℂ) (1 / 2), |f z| ≤ C ∧ ∀ w : Fin e → ℂ, (fderiv ℝ f z w) ^ 2 + (fderiv ℝ f z (Complex.I • w)) ^ 2 ≤ C * ∑ k, ‖w k‖ ^ 2 := by
  first | exact @GlobalTheory.smooth_polydisc_value_fderiv_bound | exact GlobalTheory.smooth_polydisc_value_fderiv_bound | (intros; apply GlobalTheory.smooth_polydisc_value_fderiv_bound <;> assumption)
end _root_.GlobalTheory.T
