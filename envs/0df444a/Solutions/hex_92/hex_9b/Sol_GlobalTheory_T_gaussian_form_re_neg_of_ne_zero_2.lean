-- Prove2me | solution 2 for GlobalTheory.T.gaussian_form_re_neg_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:24:22.849147+00:00
-- url     : https://prove2.me/submissions/326e1917-0dff-4c65-ba8b-bfb08364c13c

import Mathlib
import Definitions.hex_64.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzGaussianFormReNeg
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_a5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockFormApply
import Definitions.hex_34.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzGaussianFormReNegStatement
import Theorems.hex_06.hex_f6.Thm_GlobalTheory_schwartz_gaussian_form_re_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (g : SchwartzMap V ℂ), g ≠ 0 →
    (∀ x, g x = g 0 * Complex.exp (M x x)) → ∀ v, v ≠ 0 → (M v v).re < 0 := by
  first | exact @GlobalTheory.schwartz_gaussian_form_re_neg | exact GlobalTheory.schwartz_gaussian_form_re_neg | (intros; apply GlobalTheory.schwartz_gaussian_form_re_neg <;> assumption)
end _root_.GlobalTheory.T
