-- Prove2me | solution 1 for GlobalTheory.Pinch.pinched
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:00.312925+00:00
-- url     : https://prove2.me/submissions/09cca1fc-0ea5-49ba-99e5-66da4bcc76dd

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
import Theorems.hex_8c.hex_af.Thm_GlobalTheory_Pinch_pinched_spec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_7e.hex_52.Thm_GlobalTheory_DualOpen_Milnor_of_isPullback
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_0e.hex_a9.Thm_GlobalTheory_T_exists_affine_nbhd_basicOpen_standardSmooth
import Theorems.hex_6c.hex_21.Thm_GlobalTheory_T_exists_affine_open_saturated_basicOpen_preimage
import Theorems.hex_a5.hex_0b.Thm_GlobalTheory_T_pinched_chart_off_closed_part_from_base
import Theorems.hex_e6.hex_f9.Thm_GlobalTheory_T_pinched_charts_affine_of_spectra
import Theorems.hex_ed.hex_5c.Thm_GlobalTheory_T_pinched_charts_restrict_matching_opens
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (R' : Type) [CommRing R'] [Algebra R R'] [Module.Finite R R'], Function.Injective (algebraMap R R') → ∀ c : Ideal R, (∀ x ∈ c, ∀ r : R', ∃ y ∈ c, algebraMap R R' y = algebraMap R R' x * r) → ∀ (g : ℕ) (B' C Y : Scheme.{0}) (b' : B' ⟶ Sp R') (e : C ⟶ Sp (R ⧸ c)) (i : Y ⟶ B') (q : Y ⟶ C), SmoothOfRelativeDimension g b' → SmoothOfRelativeDimension g e → FinAff B' → IsPullback i (q ≫ e) (b' ≫ spMap (algebraMap R R')) (spMap (Ideal.Quotient.mk c)) → IsPullback q (i ≫ b') (e ≫ spMap (Ideal.Quotient.mk c)) (spMap (algebraMap R R')) → ∀ x : B', GlobalTheory.Pinch.Pinched g (spMap (algebraMap R R')) (spMap (Ideal.Quotient.mk c)) b' e i q x := by
  intro R _ _ R' _ _ _ hinj c hc g B' C Y b' e i q hb he hF h1 h2 x
  by_cases hx : (b' ≫ spMap (algebraMap R R')) x ∈ Set.range (spMap (Ideal.Quotient.mk c))
  swap
  · exact GlobalTheory.T.pinched_chart_off_closed_part_from_base R R' hinj c hc g B' C Y b' e i q hb x hx
  have hfin : IsFinite (spMap (algebraMap R R')) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have hcl : IsClosedImmersion (spMap (Ideal.Quotient.mk c)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨y, rfl⟩ : x ∈ Set.range i := by
    obtain ⟨t, ht⟩ := hx
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback h1 x t ht.symm
    exact ⟨y, hy⟩
  obtain ⟨O, hO, hyO, hstd⟩ := GlobalTheory.T.exists_affine_nbhd_basicOpen_standardSmooth g C _ e he (q y)
  obtain ⟨V', r, hV', hy, hV⟩ := GlobalTheory.T.exists_affine_open_saturated_basicOpen_preimage B' C Y i q (MorphismProperty.of_isPullback h1.flip hcl)
    (MorphismProperty.of_isPullback h2.flip hfin) hF y O hO hyO
  obtain ⟨q₀, k1, k2, k3⟩ := GlobalTheory.T.pinched_charts_restrict_matching_opens g _ _ _ B' C Y _ _ b' e i q h1 h2 V' (C.basicOpen r) hV
  have hsm : Smooth b' := SmoothOfRelativeDimension.smooth g b'
  have := k3 _ (GlobalTheory.T.pinched_charts_affine_of_spectra pinched_spec R R' hinj c hc g _ _ _ (V'.ι ≫ b') ((C.basicOpen r).ι ≫ e) (i ∣_ V') q₀ hV'
    (hO.basicOpen r) inferInstance (hstd r) k1 k2 ⟨y, hy⟩)
  have e0 : V'.ι ((i ∣_ V') ⟨y, hy⟩) = i y :=
    (Scheme.Hom.comp_apply (i ∣_ V') V'.ι ⟨y, hy⟩).symm.trans (by rw [morphismRestrict_ι]; rfl)
  rwa [e0] at this
end GlobalTheory.Pinch
