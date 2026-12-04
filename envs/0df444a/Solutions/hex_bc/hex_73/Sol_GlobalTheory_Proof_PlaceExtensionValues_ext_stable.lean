-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.ext_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:30.623898+00:00
-- url     : https://prove2.me/submissions/a30fb7af-8e42-4f9e-bd04-dc69ed4f9be1

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_b1.hex_35.Thm_GlobalTheory_Proof_PlaceExtensionValues_exists_ext_val
import Theorems.hex_21.hex_de.Thm_GlobalTheory_Proof_PlaceExtensionValues_ext_induction
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K K' : Type} [Field K] [Field K'] {σ : K →+* ℂ} {σ' : K' →+* ℂ} {ι : K →+* K'}
  {I : Type} [Fintype I] {n : ℕ} {lam : I → DomWeight n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {c₀ : VV K lam →ₛₗ[σ] W} {c' : VV K' lam →ₛₗ[σ'] W}
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution (hE : IsCoefExt ι lam c₀ c') (T : W →ₗ[ℂ] W) (hT : ∀ v, ∃ u, c₀ u = T (c₀ v)) (v' : VV K' lam) :
    ∃ u', c' u' = T (c' v') := by
  refine ext_induction hE (p := fun w => ∃ u', c' u' = T w) (fun v => ?_) ?_ ?_ v'
  · obtain ⟨u, hu⟩ := hT v
    obtain ⟨u', hu'⟩ := exists_ext_val hE u
    exact ⟨u', hu'.trans hu⟩
  · rintro x y ⟨u, hu⟩ ⟨u', hu'⟩
    exact ⟨u + u', by rw [map_add, map_add, hu, hu']⟩
  · rintro a x ⟨u, hu⟩
    exact ⟨a • u, by rw [map_smulₛₗ, map_smul, hu]⟩
end GlobalTheory.Proof.PlaceExtensionValues
