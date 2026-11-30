-- Prove2me | solution 1 for GlobalTheory.T.theta_projection_eigen_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:55.896512+00:00
-- url     : https://prove2.me/submissions/1f2b5ba9-26c3-4cca-83c5-60403572ba03

import Mathlib
import Definitions.hex_3d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionEigenImage
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionEigenImageStatement
import Theorems.hex_7f.hex_fe.Thm_GlobalTheory_DetInv_proj_kills_other_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (C : Type) [Field C] [Algebra O C] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (σ : Λ →+* O) (f : RL p O Λ →+* O) (ρ : Λ → Matrix (Fin h) (Fin h) (Ainf p O)) (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)) (π : (Fin h → C) →ₗ[C] (Fin N → C)), Function.Injective (algebraMap O C) → IsTheta σ f → IsFrame ρ e → IsProj C e f π → ∀ z ∈ ⨆ s : {s : Λ →+* O // s ≠ σ}, eig C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) s.1, π z = 0 := by
  first | exact @GlobalTheory.DetInv.proj_kills_other_eig | exact GlobalTheory.DetInv.proj_kills_other_eig | (intros; apply GlobalTheory.DetInv.proj_kills_other_eig <;> assumption)
end _root_.GlobalTheory.T
