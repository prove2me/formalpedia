-- Prove2me | solution 1 for GlobalTheory.BdDim.exists_isGenerated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:11:58.859384+00:00
-- url     : https://prove2.me/submissions/8bc0610d-1af0-49de-a56b-e729a6789095

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOddLevelCover
import Definitions.hex_6f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalizationAwayModel
import Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryPullback
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapClosedPointOfSurjective
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_8c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundleGeneratedOfModelIsoStatement
import Definitions.hex_28.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleOfLocallyAmpleOnAffineCoverStatement
import Definitions.hex_1b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosedLeOfTranscendenceBoundStatement
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformizationStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPelReductionLieMultiplicityStatement
import Definitions.hex_2f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizedFibresOfSignatureStatement
import Definitions.hex_58.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgClosedDescentFibreStatement
import Definitions.hex_eb.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianFibreDescendsAlgClosedStatement
import Definitions.hex_01.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianHodgeBundleIsoStatement
import Definitions.hex_7c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProperSemiabelianModelStatement
import Definitions.hex_89.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeModelSameFibreStatement
import Definitions.hex_f3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProperCompactificationStatement
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointOfTrivialO1PullbackStatement
import Definitions.hex_80.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamBaseGoodEmbedding
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_BdDim_cls_hodge
import Theorems.hex_b6.hex_a8.Thm_GlobalTheory_BdDim_isGenerated_of_cls
import Theorems.hex_43.hex_17.Thm_CrisRestriction_Bridge_CrisIncl_exists_restrict
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_10.hex_d9.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_restrict
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_10.hex_ee.Thm_GlobalTheory_BaseModelEx_exists_restrict
import Theorems.hex_ea.hex_99.Thm_GlobalTheory_BoxSymLoc_exists_restrict
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_12.hex_a8.Thm_GlobalTheory_CrisIncl_exists_restrict
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_6a.hex_96.Thm_GlobalTheory_FamAut_exists_restrict
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_5e.Thm_GlobalTheory_LieVB_isVB_omega
import Theorems.hex_6a.hex_ec.Thm_GlobalTheory_LieVB_isVB_omega_of_isGrpPullback
import Theorems.hex_51.hex_e9.Thm_GlobalTheory_LocM_SharedLaws_isProper_toroidalModel_structureMap
import Theorems.hex_10.hex_6d.Thm_GlobalTheory_Member_exists_cover_of_goodAt_all
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_3d.hex_25.Thm_GlobalTheory_ModelRestrict_exists_restrict
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_42.hex_d3.Thm_GlobalTheory_NonzeroClosedFibre_exists_restrict
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_semi
import Theorems.hex_86.hex_6a.Thm_GlobalTheory_PPAS_isVB_omega
import Theorems.hex_8b.hex_82.Thm_GlobalTheory_PolTranslate_exists_restrict
import Theorems.hex_ee.hex_af.Thm_GlobalTheory_PsiFourth_key
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_RigidSections_exists_restrict
import Theorems.hex_42.hex_e6.Thm_GlobalTheory_RosatiPower_exists_restrict
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_75.hex_38.Thm_GlobalTheory_SS_SpecialCount_exists_restrict
import Theorems.hex_a3.hex_81.Thm_GlobalTheory_SS_StrictLaw_exists_restrict
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_06.hex_c5.Thm_GlobalTheory_SecAff_pull_id
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_SecLimit_pull_id
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id
import Theorems.hex_1c.hex_f1.Thm_GlobalTheory_SiegLoc_exists_siegel_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_91.hex_79.Thm_GlobalTheory_T_ample_of_locally_ample_on_affine_cover
import Theorems.hex_a2.hex_0a.Thm_GlobalTheory_T_hodge_bundle_generated_of_model_iso
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_78.hex_2e.Thm_GlobalTheory_UnifDescent_exists_restrict
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_WeilMul_exists_restrict
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BdDim
open GlobalTheory.CechPic GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.SiegLoc
namespace GlobalTheory.BdDim
theorem _root_.solution (hE : GlobalTheory.Published.SemiAbelianHomExtension) (hS : GlobalTheory.Published.SiegelToroidalIntegral)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (hr : 1 ≤ D.p + D.q)
    (hl : ∀ p : ℕ, p.Prime → l.GoodAt p) {g : ℕ} (hg : g = Module.finrank ℚ E / 2 * (D.p + D.q)) (hg1 : 1 ≤ g)
    (hY : IsVB (omega Y.t.G) g) : ∃ a : ℕ, 0 < a ∧ IsGenerated (lbPow (hodge Y.t.G g) a) := by
  subst hg
  obtain ⟨φ, -, hφ⟩ := hS _ hg1
  obtain ⟨I, _, R, _, a, b, ω, n, ⟨hβ, -, hspan⟩, hn⟩ := GlobalTheory.Member.exists_cover_of_goodAt_all E H l c hl
  have key : ∀ i, ∃ (Z : Scheme.{0}) (v : Z ⟶ Y.X), IsOpenImmersion v ∧
      Set.range v = Y.s ⁻¹' {x | a i ∉ x.asIdeal} ∧
      ∃ N : ℕ, 0 < N ∧ IsGenerated (lbPow ((hodge Y.t.G (Module.finrank ℚ E / 2 * (D.p + D.q))).pull v) N) := fun i => by
    obtain ⟨h3, ho, hd, ha⟩ := hn i
    have h0 : algebraMap (𝓞 c.F) c.F (a i) ≠ 0 := by
      rw [ha, map_natCast]
      exact Nat.cast_ne_zero.2 (by omega)
    obtain ⟨R', _, e, ω', Y', v, hloc, hω, hded, hv, -, hrange, -, ⟨m⟩⟩ := GlobalTheory.ModelRestrict.exists_restrict Y (a i) hβ h0
    obtain ⟨F, S, s, j, _, G, _, u, BD, d, N, hd'⟩ := hφ (n i) h3 ho
    obtain ⟨κ, C, π, -, μ, -, -, -, -, -, hμ, -⟩ := exists_siegel_pull E H D l Xo c (n i) R' e ω' φ F S s j G u BD d N hr h3
      ho hd hded hω (ha ▸ hloc) hd'
    obtain ⟨-, -, -, -, hG, hsm, -, -, -, -, hN, hgen, -⟩ := hd'
    have := hG.separated
    have := Y.t.semi.separated
    have hGv := isVB_omega G (Module.finrank ℚ E / 2 * (D.p + D.q))
    have hC := isVB_omega_of_isGrpPullback hμ hGv
    have hY' := isVB_omega_of_isGrpPullback m.cart hY
    have h₁ := GlobalTheory.T.hodge_bundle_generated_of_model_iso hE E H D l Xo c R' ω' Y' C _ N hded hY' hC
      (isGenerated_of_cls hGv.isLB_det hC.isLB_det π (cls_hodge hμ hGv _) hgen)
    refine ⟨_, v, hv, hrange, N, hN, isGenerated_of_cls hY'.isLB_det (pull_isLB hY.isLB_det v) (𝟙 _) ?_ h₁⟩
    rw [cls_pull hY.isLB_det, ← cls_hodge m.cart hY hY'.isLB_det, CechPic.pull_id]
  choose Z v h₁ h₂ h₃ using key
  have := GlobalTheory.Toroidal.isProper_toroidalModel_structureMap Y
  exact GlobalTheory.T.ample_of_locally_ample_on_affine_cover Y.X _ I Z Y.s v a _ (QuasiCompact.compactSpace_of_compactSpace Y.s)
    (quasiSeparatedSpace_of_quasiSeparated Y.s) hY.isLB_det hspan h₁ h₂ h₃
end GlobalTheory.BdDim
