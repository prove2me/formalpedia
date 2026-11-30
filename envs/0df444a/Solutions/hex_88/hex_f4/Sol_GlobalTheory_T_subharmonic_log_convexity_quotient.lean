-- Prove2me | solution 1 for GlobalTheory.T.subharmonic_log_convexity_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:46:10.116805+00:00
-- url     : https://prove2.me/submissions/bf338f6a-9c61-4485-82ea-0a03343bc62e

import Mathlib
import Definitions.hex_5f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubharmonicLogConvexityQuotient
import Mathlib
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_b2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubharmonicLogConvexityQuotientStatement
import Theorems.hex_e7.hex_d7.Thm_GlobalTheory_slope_le_of_leviForm_radial_ge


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
theorem _root_.solution : ∀ (g : ℝ → ℝ) (δ c : ℝ), 0 < δ → ContDiffOn ℝ 2 g (Set.Ioo 0 δ) →
    (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < δ → -c ≤ (GlobalTheory.leviForm (fun z : ℂ => g ‖z‖) w 1 1).re) →
    ∀ t t₁ : ℝ, 0 < t → t < t₁ → t₁ < δ →
      t * deriv g t + 2 * c * t ^ 2 ≤ (g t₁ + c * t₁ ^ 2 - (g t + c * t ^ 2)) / Real.log (t₁ / t) := by
  first | exact @GlobalTheory.slope_le_of_leviForm_radial_ge | exact GlobalTheory.slope_le_of_leviForm_radial_ge | (intros; apply GlobalTheory.slope_le_of_leviForm_radial_ge <;> assumption)
end _root_.GlobalTheory.T
