-- Prove2me | solution 1 for GlobalTheory.ConsCompare.exists_act_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:53.334345+00:00
-- url     : https://prove2.me/submissions/c096f01a-7a49-413d-82f2-9b4eff10d748

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare
namespace GlobalTheory.ConsCompare
theorem _root_.solution : ∀ (O B X M : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing B] [IsDomain B] [Algebra O B] [Finite X] [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M] (T : Subalgebra O (X → O)) (T₁ : Subalgebra B (X → B)) (act : T →ₐ[O] Module.End O M), Function.Injective (algebraMap O B) → Subalgebra.toSubmodule T₁ = Submodule.span B ((fun (f : X → O) (x : X) => algebraMap O B (f x)) '' (T : Set (X → O))) → Function.Injective act → ∃ act₁ : T₁ →ₐ[B] Module.End B (B ⊗[O] M), Function.Injective act₁ ∧ ∀ (f : T) (f₁ : T₁), (∀ x, (f₁ : X → B) x = algebraMap O B ((f : X → O) x)) → act₁ f₁ = (act f).baseChange B := by
  intro O B X M _ _ _ _ _ _ _ _ _ _ _ T T₁ act hinj hs hact
  classical
  have := Fintype.ofFinite X
  have : FaithfulSMul O B := (faithfulSMul_iff_algebraMap_injective O B).2 hinj
  have : Module.Flat O B := inferInstance
  let g : T →ₐ[O] (X → B) := ((Algebra.ofId O B).compLeft X).comp T.val
  let F : B ⊗[O] T →ₐ[B] (X → B) := Algebra.TensorProduct.lift (Algebra.ofId B _) g fun _ _ => Commute.all _ _
  have hF : ∀ b f, F (b ⊗ₜ f) = b • fun x => algebraMap O B ((f : X → O) x) := fun b f => by
    rw [Algebra.smul_def]
    rfl
  have hFi : Function.Injective F := by
    have h1 := (TensorProduct.piScalarRight O O B X).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (M := B) T.val.toLinearMap Subtype.val_injective)
    have : ⇑F = ⇑(TensorProduct.piScalarRight O O B X) ∘ ⇑(T.val.toLinearMap.lTensor B) := funext fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
      | tmul b f =>
        rw [hF]
        funext x
        simp [Algebra.smul_def, mul_comm]
    rwa [this]
  have hFr : F.range = T₁ := by
    apply Subalgebra.toSubmodule_injective
    rw [hs]
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      show F z ∈ _
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | tmul b f => rw [hF]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, f.2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨1 ⊗ₜ ⟨f, hf⟩, (hF 1 _).trans (one_smul _ _)⟩
  let G : B ⊗[O] T →ₐ[B] Module.End B (B ⊗[O] M) := Algebra.TensorProduct.lift (Algebra.ofId B _)
    ((Module.End.baseChangeHom O B M).comp act) fun b _ => Algebra.commutes b _
  have hG : ∀ b f, G (b ⊗ₜ f) = b • (act f).baseChange B := fun b f => by
    rw [Algebra.smul_def]
    rfl
  have hGi : Function.Injective G := by
    let e := Module.finBasis O M
    let Φ : T →ₗ[O] (Fin (Module.finrank O M) → M) :=
      LinearMap.pi fun j => (LinearMap.applyₗ (e j)).comp act.toLinearMap
    have hΦ : Function.Injective Φ := fun f f' h => hact (e.ext fun j => congrFun h j)
    have h1 := (TensorProduct.piRight O O B fun _ : Fin (Module.finrank O M) => M).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (M := B) Φ hΦ)
    have h2 : ∀ z j, TensorProduct.piRight O O B (fun _ : Fin (Module.finrank O M) => M) (Φ.lTensor B z) j =
        G z (1 ⊗ₜ e j) := fun z j => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, Pi.add_apply, LinearMap.add_apply, hx, hy]
      | tmul b f => simp [hG, Φ, smul_tmul']
    intro z z' h
    apply h1
    funext j
    simp only [Function.comp_apply, h2, h]
  let e : B ⊗[O] T ≃ₐ[B] T₁ := (AlgEquiv.ofInjective F hFi).trans (Subalgebra.equivOfEq _ _ hFr)
  refine ⟨G.comp e.symm.toAlgHom, hGi.comp e.symm.injective, fun f f₁ h => ?_⟩
  have : e.symm f₁ = 1 ⊗ₜ f := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    show _ = F (1 ⊗ₜ f)
    rw [hF, one_smul]
    exact funext h
  show G (e.symm f₁) = _
  rw [this, hG, one_smul]
end GlobalTheory.ConsCompare
