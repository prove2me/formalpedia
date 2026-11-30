-- Prove2me | solution 1 for GlobalTheory.PerpModulus.det_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:20:07.046156+00:00
-- url     : https://prove2.me/submissions/464fd212-bae5-4454-a24d-28882275e564

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_a3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.PerpModulus
open GlobalTheory.FlagLeviGroup
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PerpModulus
theorem _root_.solution {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] (π : X →ₗ[ℂ] Y) (hπ : Function.Surjective π) (e : X →ₗ[ℂ] X)
    (f : Y →ₗ[ℂ] Y) (hef : ∀ x, π (e x) = f (π x)) (W : Submodule ℂ X) (hW : LinearMap.ker π = W)
    (he : ∀ x ∈ W, e x ∈ W) :
    LinearMap.det e = LinearMap.det (e.restrict he) * LinearMap.det f := by
  classical
  have : FiniteDimensional ℂ Y := Module.Finite.of_surjective π hπ
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  have hπW : ∀ x ∈ W, π x = 0 := fun x hx => by
    rw [← LinearMap.mem_ker, hW]
    exact hx
  have hπp : ∀ x, π x = π (((Submodule.prodEquivOfIsCompl W C hC).symm x).2 : X) := by
    intro x
    conv_lhs => rw [← (Submodule.prodEquivOfIsCompl W C hC).apply_symm_apply x,
      Submodule.coe_prodEquivOfIsCompl']
    rw [map_add, hπW _ ((Submodule.prodEquivOfIsCompl W C hC).symm x).1.2, zero_add]
  have hinj : Function.Injective (π ∘ₗ C.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hcW : (c : X) ∈ W := by
      rw [← hW, LinearMap.mem_ker]
      exact hc
    exact Subtype.ext ((Submodule.disjoint_def.mp hC.disjoint) _ hcW c.2)
  have hsurj : Function.Surjective (π ∘ₗ C.subtype) := by
    intro y
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨((Submodule.prodEquivOfIsCompl W C hC).symm x).2, (hπp x).symm⟩
  let ψ : C ≃ₗ[ℂ] Y := LinearEquiv.ofBijective (π ∘ₗ C.subtype) ⟨hinj, hsurj⟩
  let D : C →ₗ[ℂ] C := LinearMap.snd ℂ W C ∘ₗ
    ((Submodule.prodEquivOfIsCompl W C hC).symm : X →ₗ[ℂ] W × C) ∘ₗ e ∘ₗ C.subtype
  have hDf : D = (ψ.symm : Y →ₗ[ℂ] C) ∘ₗ f ∘ₗ (ψ : C →ₗ[ℂ] Y) := by
    apply LinearMap.ext
    intro c
    apply ψ.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    show π (((Submodule.prodEquivOfIsCompl W C hC).symm (e c)).2 : X) = f (π c)
    rw [← hπp, hef]
  have hdetD : LinearMap.det D = LinearMap.det f := by
    rw [hDf]
    exact LinearMap.det_conj f ψ.symm
  let e' : (W × C) →ₗ[ℂ] (W × C) := ((Submodule.prodEquivOfIsCompl W C hC).symm : X →ₗ[ℂ] W × C) ∘ₗ
    e ∘ₗ ((Submodule.prodEquivOfIsCompl W C hC) : W × C →ₗ[ℂ] X)
  have hdet' : LinearMap.det e' = LinearMap.det e := by
    have := LinearMap.det_conj e (Submodule.prodEquivOfIsCompl W C hC).symm
    rwa [LinearEquiv.symm_symm] at this
  have hinl : ∀ j, e' ((Module.finBasis ℂ W).prod (Module.finBasis ℂ C) (Sum.inl j)) =
      (e.restrict he (Module.finBasis ℂ W j), 0) := by
    intro j
    simp only [e', Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
      LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_prodEquivOfIsCompl',
      ZeroMemClass.coe_zero, add_zero]
    exact Submodule.prodEquivOfIsCompl_symm_apply_left W C hC (e.restrict he (Module.finBasis ℂ W j))
  have hinr : ∀ j, (e' ((Module.finBasis ℂ W).prod (Module.finBasis ℂ C) (Sum.inr j))).2 =
      D (Module.finBasis ℂ C j) := by
    intro j
    simp only [e', D, Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd,
      LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_prodEquivOfIsCompl',
      ZeroMemClass.coe_zero, zero_add, LinearMap.snd_apply, Submodule.subtype_apply]
  have hM : LinearMap.toMatrix ((Module.finBasis ℂ W).prod (Module.finBasis ℂ C))
      ((Module.finBasis ℂ W).prod (Module.finBasis ℂ C)) e' =
      Matrix.fromBlocks (LinearMap.toMatrix (Module.finBasis ℂ W) (Module.finBasis ℂ W) (e.restrict he))
        (LinearMap.toMatrix ((Module.finBasis ℂ W).prod (Module.finBasis ℂ C))
          ((Module.finBasis ℂ W).prod (Module.finBasis ℂ C)) e').toBlocks₁₂ 0
        (LinearMap.toMatrix (Module.finBasis ℂ C) (Module.finBasis ℂ C) D) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hinl,
        Module.Basis.prod_repr_inl]
    · rfl
    · rw [Matrix.fromBlocks_apply₂₁, LinearMap.toMatrix_apply, hinl, Module.Basis.prod_repr_inr]
      simp
    · rw [Matrix.fromBlocks_apply₂₂, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
        Module.Basis.prod_repr_inr, hinr]
  rw [← hdet', ← LinearMap.det_toMatrix ((Module.finBasis ℂ W).prod (Module.finBasis ℂ C)), hM,
    Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix, LinearMap.det_toMatrix, hdetD]
end GlobalTheory.PerpModulus
