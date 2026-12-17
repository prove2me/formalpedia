-- Prove2me | solution 1 for GlobalTheory.Pinch.exists_pic_patch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:03.431634+00:00
-- url     : https://prove2.me/submissions/32db9843-ec8f-4d1b-a1e4-bdd91e056b40

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_92.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentingSchemeOfFiniteSurjectiveLiftStatement
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
import Definitions.hex_b2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentsAdditiveLineBundleFamiliesCompareStatement
import Definitions.hex_ea.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFamilyOfPullbackFiniteSurjectiveStatement
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConductorSquareFlatBaseChangeSchemesStatement
import Definitions.hex_72.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchingSquareUnitsPatchStatement
import Definitions.hex_1e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLocalGeneratorNearFiniteSetStatement
import Definitions.hex_f1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGeneratorFiniteCoverNearPointStatement
import Definitions.hex_31.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLiftClosedSubschemeNearFibreStatement
import Definitions.hex_fc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitRatioLocalGeneratorsCommonPullbackStatement
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePinchedOfMatchingGeneratorsStatement
import Definitions.hex_5e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchedChartOffClosedPartFromBaseStatement
import Definitions.hex_ce.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineOpenSaturatedBasicOpenPreimageStatement
import Definitions.hex_d9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNbhdBasicOpenStandardSmoothStatement
import Definitions.hex_3c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchedChartsRestrictMatchingOpensStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchedChartsAffineOfSpectraStatement
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushoutQuotientSurjectiveKerEqMapStatement
import Definitions.hex_5a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubmersivePresentationAddZeroVariablesStatement
import Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorsAdaptedToQuotientGeneratorsStatement
import Definitions.hex_55.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelationsLiftVanishingConductorStatement
import Definitions.hex_86.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanRelationsConductorOfEvalEqZeroStatement
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubOneMemMulKerNakayamaFlatStatement
import Definitions.hex_8b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMvPolynomialLiftConductorCoeffsStatement
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStandardSmoothLocalizationAwayJacobianDvdStatement
import Definitions.hex_d1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutLocalizedPresentationBaseChangeStatement
import Definitions.hex_5d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRepresentingSchemePinchedBase
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_03.hex_f1.Thm_GlobalTheory_T_exists_lineBundle_localGenerator_near_finiteSet
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_T_exists_lineBundle_pinched_of_matching_generators
import Theorems.hex_01.hex_65.Thm_GlobalTheory_T_exists_local_generator_finite_cover_near_point
import Theorems.hex_24.hex_99.Thm_GlobalTheory_T_exists_unit_lift_closed_subscheme_near_fibre
import Theorems.hex_bf.hex_11.Thm_GlobalTheory_T_exists_unit_ratio_local_generators_common_pullback
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_T_pinchingSquare_unitsPatch
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_3c.Thm_GlobalTheory_Vert_VertDiv_cls_eq_iff
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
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
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Pinch
namespace GlobalTheory.Pinch
theorem _root_.solution : ∀ (X X' Z Z' : Scheme.{0}) (p : X' ⟶ X) (i : Z ⟶ X) (i' : Z' ⟶ X') (p' : Z' ⟶ Z), IsPullback i' p' p i → IsFinite p → IsClosedImmersion i → GlobalTheory.Pinch.Cond p i → ∀ (c' : Pic X') (d : Pic Z), GlobalTheory.CechPic.pull i' c' = GlobalTheory.CechPic.pull p' d → ∃ c : Pic X, GlobalTheory.CechPic.pull p c = c' := by
  intro X X' Z Z' p i i' p' hsq hp hi hc c' d h
  obtain ⟨L', hL', rfl⟩ := cls_surj c'
  obtain ⟨N, hN, rfl⟩ := cls_surj d
  obtain ⟨w, hw⟩ := (cls_eq_iff (pull_isLB hL' i') (pull_isLB hN p')).1 h
  have hw' : ∀ z : Z', p (i' z) = i (p' z) := fun z ↦ by
    rw [← Scheme.Hom.comp_apply, hsq.w, Scheme.Hom.comp_apply]
  have loc : ∀ x : X, ∃ (W : X.Opens) (a : ∀ k, Γ(X', p ⁻¹ᵁ W ⊓ L'.U k)ˣ) (b : ∀ l, Γ(Z, i ⁻¹ᵁ W ⊓ N.U l)ˣ),
      x ∈ W ∧ GlobalTheory.Pinch.LocGen L' (p ⁻¹ᵁ W) a ∧ GlobalTheory.Pinch.LocGen N (i ⁻¹ᵁ W) b ∧ GlobalTheory.Pinch.Matches i' p' w a b := by
    intro x
    obtain ⟨W₁, a, h₁, ha⟩ := GlobalTheory.T.exists_local_generator_finite_cover_near_point GlobalTheory.T.exists_lineBundle_localGenerator_near_finiteSet X X' p hp L' hL' x
    obtain ⟨W₂, b, h₂, hb⟩ := GlobalTheory.T.exists_local_generator_finite_cover_near_point GlobalTheory.T.exists_lineBundle_localGenerator_near_finiteSet X Z i inferInstance N hN x
    obtain ⟨u, hu⟩ := GlobalTheory.T.exists_unit_ratio_local_generators_common_pullback X' Z Z' i' p' L' N hL' hN w hw _ _ a b ha hb (i' ⁻¹ᵁ (p ⁻¹ᵁ (W₁ ⊓ W₂)))
      (fun z hz ↦ hz.1) (fun z hz ↦ show i (p' z) ∈ W₂ from hw' z ▸ hz.2)
    obtain ⟨W, u', hW, hx, hu'⟩ := GlobalTheory.T.exists_unit_lift_closed_subscheme_near_fibre X X' Z Z' p i i' p' hsq hp hi (W₁ ⊓ W₂) x ⟨h₁, h₂⟩ u
    have l₁ : ∀ k, p ⁻¹ᵁ W ⊓ L'.U k ≤ p ⁻¹ᵁ W₁ ⊓ L'.U k := fun k y hy ↦ ⟨(hW hy.1).1, hy.2⟩
    have l₂ : ∀ l, i ⁻¹ᵁ W ⊓ N.U l ≤ i ⁻¹ᵁ W₂ ⊓ N.U l := fun k y hy ↦ ⟨(hW hy.1).2, hy.2⟩
    refine ⟨W, fun k ↦ res inf_le_left u' * res (l₁ k) (a k), fun l ↦ res (l₂ l) (b l), hx, ?_, ?_, ?_⟩
    · intro y k k' hy hk hk'
      have m : (𝟙 X' : X' ⟶ X') y ∈ p ⁻¹ᵁ W ⊓ L'.U k := ⟨hy, hk⟩
      have m' : (𝟙 X' : X' ⟶ X') y ∈ p ⁻¹ᵁ W ⊓ L'.U k' := ⟨hy, hk'⟩
      rw [map_mul, map_mul, gm_res _ _ _ m, gm_res _ _ _ m, gm_res _ _ _ m', gm_res _ _ _ m',
        ha y k k' (hW hy).1 hk hk', mul_left_comm]
    · intro y k k' hy hk hk'
      have m : (𝟙 Z : Z ⟶ Z) y ∈ i ⁻¹ᵁ W ⊓ N.U k := ⟨hy, hk⟩
      have m' : (𝟙 Z : Z ⟶ Z) y ∈ i ⁻¹ᵁ W ⊓ N.U k' := ⟨hy, hk'⟩
      rw [gm_res _ _ _ m, gm_res _ _ _ m', hb y k k' (hW hy).2 hk hk']
    · intro z k l h1 h2 hk hl
      have m : i' z ∈ p ⁻¹ᵁ W ⊓ L'.U k := ⟨h1, hk⟩
      have m' : p' z ∈ i ⁻¹ᵁ W ⊓ N.U l := ⟨h2, hl⟩
      rw [map_mul, gm_res _ _ _ m, gm_res _ _ _ m, gm_res _ _ _ m', hu' z h1]
      exact hu z k l (hW h1) hk hl
  choose W a b hx ha hb hm using loc
  obtain ⟨L, hL, hiso⟩ := GlobalTheory.T.exists_lineBundle_pinched_of_matching_generators X X' Z Z' p i i' p' hsq.w (GlobalTheory.T.pinchingSquare_unitsPatch X X' Z Z' p i i' p' hsq inferInstance hi hc)
    L' N hL' hN w W a b hx ha hb hm
  exact ⟨cls L hL, (cls_eq_iff (pull_isLB hL p) hL').2 hiso⟩
end GlobalTheory.Pinch
