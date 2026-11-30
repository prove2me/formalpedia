-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.neg_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:18.57625+00:00
-- url     : https://prove2.me/submissions/bf2f60a1-8728-4b0b-ab3d-c8a490012951

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_MomOne_TorsionReduction_norm_lin_le
import Theorems.hex_25.hex_ae.Thm_GlobalTheory_MomOne_TorsionReduction_norm_cubic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution {a₁ a₂ a₃ a₄ a₆ x y : K} {M : ℝ} (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1) (h₃ : ‖a₃‖ ≤ 1)
    (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1) (hM : 1 < M) (hx : M ≤ ‖x‖)
    (h : y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    ‖x / y + x / (-y - a₁ * x - a₃)‖ ≤ M⁻¹ := by
  have hx1 : 1 < ‖x‖ := by linarith
  have hn : ‖y * (-y - a₁ * x - a₃)‖ = ‖x‖ ^ 3 := by
    rw [← norm_cubic h₂ h₄ h₆ hx1, ← h, ← norm_neg]
    congr 1
    ring
  have x0 : 0 < ‖x‖ := by linarith
  have h0 : y * (-y - a₁ * x - a₃) ≠ 0 := by
    rw [← norm_pos_iff, hn]; positivity
  rw [div_add_div _ _ (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), norm_div, hn,
    show x * (-y - a₁ * x - a₃) + y * x = -(x * (a₁ * x + a₃)) by ring, norm_neg, norm_mul]
  have := norm_lin_le h₁ h₃ hx1
  calc _ ≤ ‖x‖ * ‖x‖ / ‖x‖ ^ 3 := by gcongr
    _ = ‖x‖⁻¹ := by field_simp
    _ ≤ M⁻¹ := by gcongr
end GlobalTheory.MomOne.TorsionReduction
