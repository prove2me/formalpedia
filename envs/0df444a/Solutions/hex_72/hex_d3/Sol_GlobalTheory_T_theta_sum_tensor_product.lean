-- Prove2me | solution 1 for GlobalTheory.T.theta_sum_tensor_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:40.203942+00:00
-- url     : https://prove2.me/submissions/78bc2eca-c7cb-4e0e-aa66-198cee37ea1c

import Mathlib
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_d4.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularityStatement
import Theorems.hex_20.hex_35.Thm_GlobalTheory_CompanionTheory_ThetaBox_theta_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [Invertible (2 : AdeleRing (𝓞 F) F)] (κ κ' : Type) [Fintype κ] [Fintype κ'], ∀ φ₁ ∈ schA F κ, ∀ φ₂ ∈ schA F κ', boxFun φ₁ φ₂ ∈ schA F (κ ⊕ κ') ∧ thetaSum F (boxFun φ₁ φ₂) = thetaSum F φ₁ * thetaSum F φ₂ := by
  first | exact @GlobalTheory.CompanionTheory.ThetaBox.theta_box | exact GlobalTheory.CompanionTheory.ThetaBox.theta_box | (intros; apply GlobalTheory.CompanionTheory.ThetaBox.theta_box <;> assumption)
end _root_.GlobalTheory.T
