-- Prove2me | solution 1 for GlobalTheory.T.cpSeries_bounded_theta_level_value_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:34:00.609146+00:00
-- url     : https://prove2.me/submissions/3c4206c9-8e4a-45ee-b5a7-b997ccf47db4

import Mathlib
import Definitions.hex_b5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOne
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOneStatement
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_MomN_ThetaQuot_bd_one_hat_of_theta_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]) (θ G : ℂ → ℂ) (a : ℕ), d.Prime → d % 16 = 7 → Split d q → q ≠ 2 → IsOK d M.L → M.MChart ω → IsTh d θ → Differentiable ℂ G → G 0 = 1 → (∀ x, InOK d x → ∀ z, G (z + x) * (Complex.exp ((Real.pi : ℂ) * Complex.I * ((Complex.normSq x : ℝ) : ℂ)) * Complex.exp (-(Real.pi : ℂ) * h1 d z x - (Real.pi : ℂ) / 2 * h1 d x x)) ^ a = G z) → (∀ z, G z = 0 → PrimeTo d q z) → Bd 1 (hat M.ι (C ω * logS) G) := by
  first | exact @GlobalTheory.MomN.ThetaQuot.bd_one_hat_of_theta_level | exact GlobalTheory.MomN.ThetaQuot.bd_one_hat_of_theta_level | (intros; apply GlobalTheory.MomN.ThetaQuot.bd_one_hat_of_theta_level <;> assumption)
end _root_.GlobalTheory.T
