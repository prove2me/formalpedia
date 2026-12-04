-- Prove2me | solution 1 for GlobalTheory.StepTwo.StartInd.exists_equiv_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:51:20.974798+00:00
-- url     : https://prove2.me/submissions/d2031cf7-be95-446f-8aac-4b65c2be2ef1

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_29.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNormalSubgroupUnderInertia
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleChangeScalarsBack
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.StepTwo GlobalTheory.StepTwo.StartInd
namespace GlobalTheory.StepTwo.StartInd
theorem _root_.solution {Λ Λ' V W W' : Type} [CommRing Λ] [CommRing Λ'] [AddCommGroup V] [Module Λ V] [Module Λ' V]
    [AddCommGroup W] [Module Λ W] [AddCommGroup W'] [Module Λ' W'] (π : Λ →+* Λ') (hπ : Function.Surjective π)
    (hs : ∀ (a : Λ) (m : V), a • m = π a • m) (K : Submodule Λ V) (K' : Submodule Λ' V) (hK : ∀ x, x ∈ K' ↔ x ∈ K)
    (S : Submodule Λ W) (S' : Submodule Λ' W') (f : W →ₛₗ[π] W') (hf : Function.Bijective f) (hS : ∀ x, f x ∈ S' ↔ x ∈ S)
    (e : K ≃ₗ[Λ] S) : ∃ e' : K' ≃ₗ[Λ'] S', ∀ x : K', (e' x).1 = f (e ⟨x.1, (hK _).1 x.2⟩).1 := by
  let g : K' →ₗ[Λ'] S' :=
    { toFun := fun x => ⟨f (e ⟨x.1, (hK _).1 x.2⟩).1, (hS _).2 (Subtype.prop _)⟩
      map_add' := fun x y => Subtype.ext (by
        change _ = f _ + f _
        rw [← map_add, ← Submodule.coe_add, ← map_add]; rfl)
      map_smul' := fun a x => Subtype.ext (by
        obtain ⟨a, rfl⟩ := hπ a
        change _ = π a • f _
        rw [← LinearMap.map_smulₛₗ, ← Submodule.coe_smul, ← map_smul]
        exact congrArg (fun t => f (e t).1) (Subtype.ext (hs a x.1).symm)) }
  refine ⟨LinearEquiv.ofBijective g ⟨fun x y hxy => ?_, fun y => ?_⟩, fun _ => rfl⟩
  · exact Subtype.ext (congrArg Subtype.val (e.injective (Subtype.ext (hf.1 (congrArg Subtype.val hxy)))) :)
  · obtain ⟨w, hw⟩ := hf.2 y.1
    obtain ⟨x, hx⟩ := e.surjective ⟨w, (hS _).1 (hw ▸ y.2)⟩
    refine ⟨⟨x.1, (hK _).2 x.2⟩, Subtype.ext ?_⟩
    change f (e x).1 = _
    rw [hx, hw]
end GlobalTheory.StepTwo.StartInd
