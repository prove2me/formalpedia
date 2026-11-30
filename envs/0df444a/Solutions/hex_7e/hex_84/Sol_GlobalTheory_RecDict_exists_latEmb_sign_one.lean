-- Prove2me | solution 1 for GlobalTheory.RecDict.exists_latEmb_sign_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:11:03.35569+00:00
-- url     : https://prove2.me/submissions/2f2179b4-0f6e-41a9-a1dc-ea9146c3ddca

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelGoodAndSign
import Definitions.hex_27.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_PosIndexMapEqCardOfCongrDiagonal
import Definitions.hex_57.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NegIndexTransposeOfHasSignature
import Theorems.hex_e9.hex_d7.Thm_GlobalTheory_RecDict_cc_gmW
import Theorems.hex_8c.hex_b3.Thm_GlobalTheory_RecDict_trace_herm_gmW
import Theorems.hex_e1.hex_10.Thm_GlobalTheory_RecDict_posIndex_gmW
import Theorems.hex_f5.hex_f9.Thm_GlobalTheory_RecDict_latG_one
import Theorems.hex_a8.hex_18.Thm_GlobalTheory_RecDict_span_latW
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_83.hex_af.Thm_GlobalTheory_HermSign_signature_of_model
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_56.hex_3a.Thm_GlobalTheory_Inertia_gram_eq_sgn_iff
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_15.hex_4b.Thm_GlobalTheory_RecDict_level_good_and_sign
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
noncomputable section
open GlobalTheory GlobalTheory.RecDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.RecDict
theorem _root_.solution : ∀ (D : D7) (Q : Par D), Q.Pins → ∀ j (hj : InR D j), ∃ io : (Q.Dw j).La →ₗ[𝓞 D.host.E] (Fin (D.sp.W j).rank → D.host.E), LatEmb (D.sp.W j) io ∧ LatIsom (D.sp.W j) (Q.Dw j).EF io ∧ (∀ a b, cc (gmW (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) a b) = gmW (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) b a) ∧ (gmW (D.sp.W j) (D.sp.W_rank j hj.1 hj.2)).det ≠ 0 ∧ Submodule.span D.host.E (Set.range io) = ⊤ ∧ ∀ x y, (((Q.Dw j).EF x y : ℤ) : ℚ) = Algebra.trace ℚ D.host.E (-(-D.host.xi0) * herm (gmW (D.sp.W j) (D.sp.W_rank j hj.1 hj.2)) (io x ∘ Fin.cast (D.sp.W_rank j hj.1 hj.2).symm) (io y ∘ Fin.cast (D.sp.W_rank j hj.1 hj.2).symm)) := by
  intro D Q hQ j hj
  obtain ⟨hp, hq, φ, ε, hinj, hrange, hEF⟩ := hQ.2.2.2 j hj
  have hr := D.sp.W_rank j hj.1 hj.2
  let f := ((D.sp.W j).frame.equivFun.restrictScalars (𝓞 D.host.E)).toLinearMap
  have hf : ∀ x, f x = (D.sp.W j).frame.equivFun x := fun _ => rfl
  have hio : Function.Injective (f ∘ₗ φ) := (D.sp.W j).frame.equivFun.injective.comp hinj
  have hdet := (posIndex_gmW (D.sp.W j) (D.sp.W_sig j) hr D.host.φ₀).2
  have hφ : Set.range φ = (latW D j : Set (D.sp.W j).V) := by
    rw [← LinearMap.coe_range, hrange]
    rfl
  have hspan : Submodule.span D.host.E (Set.range (f ∘ₗ φ)) = ⊤ := by
    have : Set.range (f ∘ₗ φ) = (D.sp.W j).frame.equivFun.toLinearMap '' Set.range φ := by
      rw [← Set.range_comp]
      rfl
    rw [this, Submodule.span_image, hφ, span_latW, Submodule.map_top, LinearEquiv.range]
  have hε : ε = 1 := by
    rcases Int.units_eq_one_or ε with h | h
    · exact h
    exfalso
    subst h
    let c : (Fin (D.sp.W j).rank → D.host.E) ≃ₗ[D.host.E] (Fin D.R.r → D.host.E) :=
      LinearEquiv.funCongrLeft D.host.E D.host.E (finCongr hr.symm)
    let ψ : (Q.Dw j).La →ₗ[𝓞 D.host.E] (Fin D.R.r → D.host.E) :=
      (c.restrictScalars (𝓞 D.host.E)).toLinearMap ∘ₗ f ∘ₗ φ
    have hψ : ∀ x, ψ x = (D.sp.W j).frame.equivFun (φ x) ∘ Fin.cast hr.symm := fun _ => rfl
    have hτ : D.host.φ₀ (Q.H.rt : D.host.E) = Q.H.rt0 := by rw [hQ.1.2.1, hQ.1.2.2.1]
    have hξ : cc (-D.host.xi0) = -(-D.host.xi0) := by
      rw [cc, map_neg, conj_xi0_alt]
    have hsp : Submodule.span D.host.E (Set.range ψ) = ⊤ := by
      have : Set.range ψ = c.toLinearMap '' Set.range (f ∘ₗ φ) := by
        rw [← Set.range_comp]
        rfl
      rw [this, Submodule.span_image, hspan, Submodule.map_top, LinearEquiv.range]
    have hform : ∀ x y, (((Q.Dw j).EF x y : ℤ) : ℚ) =
        Algebra.trace ℚ D.host.E (-D.host.xi0 * herm (gmW (D.sp.W j) hr) (ψ x) (ψ y)) := by
      intro x y
      rw [hEF, hψ, hψ, neg_mul, map_neg, trace_herm_gmW]
      simp
    obtain ⟨P, hP, hPg⟩ := (GlobalTheory.HermSign.signature_of_model D.host.E Q.H (Q.Dw j) D.R.r (-D.host.xi0)
      (gmW (D.sp.W j) hr) ψ hξ ⟨c.injective.comp hio, hsp, cc_gmW _ hr, hdet, hform⟩ D.host.φ₀ hτ).2
      ((level_good_and_sign D Q hQ).2.2 _ hτ)
    have hm := D.R.m_add_three_le_k
    have h1 := hj.1
    have h2 := hj.2
    have hle : (Q.Dw j).p ≤ D.R.r := by
      rw [hp]
      simp only [Ranks.sigW, Ranks.r]
      omega
    have h3 := (GlobalTheory.Inertia.gram_eq_sgn_iff D.host.φ₀ (cc_gmW _ hr) hdet _).1 ⟨hle, P, hP, hPg⟩
    rw [(posIndex_gmW (D.sp.W j) (D.sp.W_sig j) hr D.host.φ₀).1, D.sp.W_sigval j hj.1 hj.2, hp] at h3
    simp only [Ranks.sigW] at h3
    omega
  subst hε
  refine ⟨f ∘ₗ φ, ⟨hio, ?_⟩, ⟨1, fun x y => ?_⟩, cc_gmW _ hr, hdet, hspan, fun x y => ?_⟩
  · rw [latG_one, LinearMap.range_comp, hrange]
  · rw [hEF, LinearMap.comp_apply, LinearMap.comp_apply, hf, hf, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  · rw [hEF, LinearMap.comp_apply, LinearMap.comp_apply, hf, hf, neg_neg, trace_herm_gmW]
    simp
end GlobalTheory.RecDict
