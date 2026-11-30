-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBox.thetaSum_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:05:00.362134+00:00
-- url     : https://prove2.me/submissions/3cbee40b-30f7-42de-ae3d-1125990d2afe

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct ContDiff Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBox
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.ThetaBox
theorem _root_.solution {κ κ' : Type} [Fintype κ] [Fintype κ'] {φ₁ : (κ → AdeleRing (𝓞 F) F) → ℂ}
    {φ₂ : (κ' → AdeleRing (𝓞 F) F) → ℂ} (h₁ : φ₁ ∈ schA F κ) (h₂ : φ₂ ∈ schA F κ') :
    thetaSum F (boxFun φ₁ φ₂) = thetaSum F φ₁ * thetaSum F φ₂ := by
  have s1 := GlobalTheory.CompanionTheory.ThetaAdm.summable_schA F h₁
  have s2 := GlobalTheory.CompanionTheory.ThetaAdm.summable_schA F h₂
  unfold GlobalTheory.WeilM.thetaSum
  rw [tsum_mul_tsum_of_summable_norm s1 s2, ← (Equiv.sumArrowEquivProdArrow κ κ' F).tsum_eq]
  exact tsum_congr (fun ξ => rfl)
end GlobalTheory.CompanionTheory.ThetaBox
