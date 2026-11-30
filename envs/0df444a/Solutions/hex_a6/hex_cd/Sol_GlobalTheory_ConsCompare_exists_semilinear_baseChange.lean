-- Prove2me | solution 1 for GlobalTheory.ConsCompare.exists_semilinear_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:03:36.56713+00:00
-- url     : https://prove2.me/submissions/eac31ca0-3f15-4d91-82aa-49c02a22e3f6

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
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
theorem _root_.solution : ∀ (O B M : Type) [CommRing O] [IsDomain O] [CommRing B] [IsDomain B] [Algebra O B] [AddCommGroup M] [Module O M] (κ : FractionRing O →+* FractionRing B), (∀ a : O, κ (algebraMap O (FractionRing O) a) = algebraMap B (FractionRing B) (algebraMap O B a)) → ∃ ι : (FractionRing O ⊗[O] M) →ₛₗ[κ] (FractionRing B ⊗[B] (B ⊗[O] M)), (∀ S : Set (FractionRing O ⊗[O] M), Submodule.span (FractionRing O) S = ⊤ → Submodule.span (FractionRing B) (ι '' S) = ⊤) ∧ ∀ S : Set (FractionRing O ⊗[O] M), Submodule.span O S = LinearMap.range (TensorProduct.mk O (FractionRing O) M 1) → Submodule.span B (ι '' S) = LinearMap.range (TensorProduct.mk B (FractionRing B) (B ⊗[O] M) 1) := by
  intro O B M _ _ _ _ _ _ _ κ hκ
  let F : FractionRing O →+ M →+ FractionRing B ⊗[B] (B ⊗[O] M) :=
    { toFun := fun k =>
        { toFun := fun m => κ k ⊗ₜ (1 ⊗ₜ m), map_zero' := by simp
          map_add' := fun _ _ => by simp [tmul_add] }
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp [add_tmul] }
  have hsm : ∀ (a : O) (l : FractionRing B) (m : M), (l ⊗ₜ[B] ((1 : B) ⊗ₜ[O] (a • m)) :
      FractionRing B ⊗[B] (B ⊗[O] M)) = algebraMap O B a • l ⊗ₜ[B] ((1 : B) ⊗ₜ[O] m) := fun a l m => by
    rw [tmul_smul a (1 : B) m, ← algebraMap_smul B a, tmul_smul]
  let ι₀ := TensorProduct.liftAddHom (R := O) F fun a k m => by
    show κ (a • k) ⊗ₜ _ = κ k ⊗ₜ _
    rw [hsm, smul_tmul', Algebra.smul_def, Algebra.smul_def, map_mul, hκ]
  have hι : ∀ k m, ι₀ (k ⊗ₜ m) = κ k ⊗ₜ (1 ⊗ₜ m) := fun _ _ => rfl
  let ι : (FractionRing O ⊗[O] M) →ₛₗ[κ] (FractionRing B ⊗[B] (B ⊗[O] M)) :=
    { toFun := ι₀, map_add' := ι₀.map_add
      map_smul' := fun c z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul k m => rw [smul_tmul', hι, hι, smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
        | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }
  have hι' : ∀ m, ι (1 ⊗ₜ m) = 1 ⊗ₜ (1 ⊗ₜ m) := fun m => (hι 1 m).trans (by rw [map_one])
  refine ⟨ι, fun S hS => ?_, fun S hS => ?_⟩
  · have h1 : ∀ z, ι z ∈ Submodule.span (FractionRing B) (ι '' S) := fun z => by
      have hz : z ∈ Submodule.span (FractionRing O) S := hS ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul l y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [tmul_add]; exact Submodule.add_mem _ hx hy
      | tmul b m =>
        have : (l ⊗ₜ[B] (b ⊗ₜ[O] m) : FractionRing B ⊗[B] (B ⊗[O] M)) = (b • l) • ι (1 ⊗ₜ m) := by
          rw [hι', smul_tmul', smul_eq_mul, mul_one, smul_tmul, smul_tmul', smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (h1 _)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨m, rfl⟩ : z ∈ LinearMap.range (TensorProduct.mk O (FractionRing O) M 1) :=
        hS ▸ Submodule.subset_span hz
      exact ⟨1 ⊗ₜ m, (hι' m).symm⟩
    · have h1 : ∀ z ∈ Submodule.span O S, ι z ∈ Submodule.span B (ι '' S) := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx =>
          rw [← algebraMap_smul (FractionRing O), map_smulₛₗ, hκ, algebraMap_smul]
          exact Submodule.smul_mem _ _ hx
      rintro _ ⟨y, rfl⟩
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | tmul b m =>
        have : TensorProduct.mk B (FractionRing B) (B ⊗[O] M) 1 (b ⊗ₜ[O] m) = b • ι (1 ⊗ₜ m) := by
          rw [hι', ← tmul_smul, smul_tmul', smul_eq_mul, mul_one]
          rfl
        rw [this]
        exact Submodule.smul_mem _ _ (h1 _ (hS ▸ ⟨m, rfl⟩))
end GlobalTheory.ConsCompare
