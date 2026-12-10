-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_acyc_NT_bd775e2075d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T10:48:39.140601+00:00
-- url     : https://prove2.me/submissions/916f13b2-52c5-4ec6-851a-f5c266de8fd5

import Mathlib
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Definitions.hex_d9.hex_6c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_TagIso
import Definitions.hex_81.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsDPMorphismId
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_4f.hex_8c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CrystallineDeRham
import Theorems.hex_03.hex_65.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_lev_73fc5b3f4e96
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_83.hex_ed.Thm_GlobalTheory_AbDual_IsCorrForm_unique
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e1.hex_ff.Thm_GlobalTheory_AbelianImage_exists_lift
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_39.hex_49.Thm_GlobalTheory_AlgTower_exists_lift
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_b0.hex_5b.Thm_GlobalTheory_ArcQ_NormalForm_ExFr_exists_lift
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_ee.hex_63.Thm_GlobalTheory_AutFin_Acts_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_1f.hex_70.Thm_GlobalTheory_CosetCrit_exists_lift
import Theorems.hex_32.hex_77.Thm_GlobalTheory_CoverGlue_exists_lift
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_Cris_SmallDescent_IsLoc_hom_ext
import Theorems.hex_36.hex_37.Thm_GlobalTheory_Degen_FormOnto_exists_lift
import Theorems.hex_34.hex_39.Thm_GlobalTheory_DenseBasis_exists_lift
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_DepthExt_exists_lift
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_Ex_ArcLift_exists_lift
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_Ex_QStr_exists_lift
import Theorems.hex_cb.hex_7d.Thm_GlobalTheory_Ex_RecPeriods_exists_lift
import Theorems.hex_00.hex_bd.Thm_GlobalTheory_Ex_StepInh_exists_lift
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_ExtLB_exists_lift
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_FibreLinInd_exists_lift
import Theorems.hex_e7.hex_9a.Thm_GlobalTheory_FlagTan_IsShift_unique
import Theorems.hex_1f.hex_36.Thm_GlobalTheory_FlagTan_IsVert_unique
import Theorems.hex_5f.hex_f5.Thm_GlobalTheory_FlagTan_exists_lift
import Theorems.hex_45.hex_06.Thm_GlobalTheory_FormalLog_CZ_nil
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_FrameCmp_exists_lift
import Theorems.hex_02.hex_f5.Thm_GlobalTheory_FrameEval_ChartCover_exists_lift
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_FrameGen_exists_lift
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Frames_ChartCover_exists_lift
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_e1.hex_06.Thm_GlobalTheory_FullDescent_exists_lift
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_87.hex_3a.Thm_GlobalTheory_GenericExtend_exists_lift
import Theorems.hex_ad.hex_ec.Thm_GlobalTheory_GenericHom_exists_lift
import Theorems.hex_95.hex_63.Thm_GlobalTheory_GenericPol_exists_lift
import Theorems.hex_e5.hex_34.Thm_GlobalTheory_GroupGlue_exists_lift
import Theorems.hex_66.hex_54.Thm_GlobalTheory_HasFields_exists_lift
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_HermLB_IsArithHeight_unique
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_HermLB_IsSelfInter_unique
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_32.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_HasPeriod_unique
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_c2.hex_28.Thm_GlobalTheory_IntegralGt_exists_lev
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_IsoDesc_exists_lift
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_ba.hex_3c.Thm_GlobalTheory_LN_ArcClause_exists_lift
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_2d.hex_dd.Thm_GlobalTheory_Models_Cpt_Above_exists_lift
import Theorems.hex_12.hex_24.Thm_GlobalTheory_OneBasis_Calc_exists_lift
import Theorems.hex_57.hex_25.Thm_GlobalTheory_OneBasis_Places_exists_lift
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_53.hex_30.Thm_GlobalTheory_PointDescent_exists_lift
import Theorems.hex_a9.hex_21.Thm_GlobalTheory_PointQuot_exists_lift
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Published_GrothendieckMessing_LiftHom_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_QuasiAffineTorus_exists_lift
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_80.hex_3a.Thm_GlobalTheory_RelExp_exists_lift
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_a2.hex_af.Thm_GlobalTheory_SS_ArcInf_exists_lift
import Theorems.hex_67.hex_44.Thm_GlobalTheory_SS_Dil_exists_lift
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_c4.hex_a8.Thm_GlobalTheory_SS_OrdProd_exists_lift
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_SS_PowLocus_exists_lift
import Theorems.hex_fb.hex_dc.Thm_GlobalTheory_SS_Smoothening_exists_lift
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_SS_Weight_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_2c.hex_76.Thm_GlobalTheory_SecLiftClosed_exists_lift
import Theorems.hex_4f.hex_b2.Thm_GlobalTheory_SecLift_exists_lift
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_SecLimit_exists_lift
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_f9.hex_55.Thm_GlobalTheory_SemiAbelianDescent_exists_lift
import Theorems.hex_73.hex_95.Thm_GlobalTheory_SerreLemma_exists_lift
import Theorems.hex_63.hex_c0.Thm_GlobalTheory_SharpPull_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SpecialTorsion_exists_lift
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_71.hex_2a.Thm_GlobalTheory_Specialise_Specializes_le_preimage
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_Specialise_exists_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_bc.hex_9d.Thm_GlobalTheory_TorsionGenus_exists_lift
import Theorems.hex_08.hex_be.Thm_GlobalTheory_TorsionTranslate_exists_lift
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_ea.hex_02.Thm_GlobalTheory_TorusLift_exists_lift
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_a7.hex_93.Thm_GlobalTheory_TripleGlue_exists_lift
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_79.hex_61.Thm_GlobalTheory_UU_BiLift_exists_lift
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_UU_TQ_exists_lift
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_cd.hex_20.Thm_GlobalTheory_UU_TowerEx_exists_lift
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_Unif_PolyStep_exists_lift
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_04.hex_6f.Thm_GlobalTheory_WeightScale_AddsByLaws_unique
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_ZH_ClosLift_exists_lift
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_ZH_ClosureLifting_exists_lift
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ZH_SecCoord_exists_lift
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_86.hex_80.Thm_GlobalTheory_ZH_TorsionValue_exists_lift
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_74.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_exists_lift
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_c7.hex_30.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lev_cb824b128c2f
import Theorems.hex_c4.hex_26.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lift_90a0816ea782
import Theorems.hex_ae.hex_c2.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Tag_hom_ext_f153c4658b85
import Theorems.hex_78.hex_77.Thm_P2M_FubiniStudyChowHeightFormula__Adr_acyc_of_coprod_19beab630525
import Theorems.hex_b1.hex_59.Thm_P2M_FubiniStudyChowHeightFormula__Adr_bas_inN_1477a95f9b45
import Theorems.hex_67.hex_69.Thm_P2M_FubiniStudyChowHeightFormula__Adr_bas_le_2b3dfbae37f8
import Theorems.hex_0f.hex_e3.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_coprod_1094026f3e90
import Theorems.hex_1a.hex_32.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_898c551a6d79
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}}
variable {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (T : Tag (dp0 R) s (chartOpen s)) :
    Acyc R (CostructuredArrow (NT κ (chartOpen s)).ι T) := by
  obtain ⟨n, hn, hT⟩ := exists_lev T.T.nil
  obtain ⟨a₀⟩ := exists_lift T.k T.T T.le
  let D := CostructuredArrow (NT κ (chartOpen s)).ι T
  let mk : ∀ (S : Thick (dp0 R) s) (_ : InN κ S) (_ : ⊤ ≤ S.x ⁻¹ᵁ T.k.1.1) (_ : S ⟶ T.T), D := fun S hS h c ↦
    CostructuredArrow.mk (Y := (⟨⟨S, T.k, h⟩, hS⟩ : (NT κ (chartOpen s)).FullSubcategory))
      (⟨c, le_rfl⟩ : Tag.Hom (⟨S, T.k, h⟩ : Tag (dp0 R) s (chartOpen s)) T)
  let c : ∀ a : D, a.left.obj.T ⟶ T.T := fun a ↦ Tag.Hom.f a.hom
  have hk : ∀ a : D, chartOpen s a.left.obj.k ≤ chartOpen s T.k := fun a ↦ Tag.Hom.le a.hom
  have hle : ∀ a : D, ⊤ ≤ a.left.obj.T.x ⁻¹ᵁ T.k.1.1 := fun a p hp ↦ hk a (a.left.obj.le hp)
  let u : ∀ {a b : D}, (a ⟶ b) → (a.left.obj.T ⟶ b.left.obj.T) := fun f ↦ Tag.Hom.f f.left.hom
  have hu : ∀ {a b : D} (f : a ⟶ b), u f ≫ c b = c a := fun f ↦
    congrArg Tag.Hom.f (CostructuredArrow.w f)
  have ext : ∀ {a b : D} (f g : a ⟶ b), u f = u g → f = g := fun f g h ↦
    CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Tag.hom_ext h))
  let hom : ∀ (a b : D) (φ : a.left.obj.T ⟶ b.left.obj.T) (_ : chartOpen s a.left.obj.k ≤ chartOpen s b.left.obj.k)
      (_ : φ ≫ c b = c a), a ⟶ b := fun a b φ h e ↦
    CostructuredArrow.homMk (ObjectProperty.homMk (⟨φ, h⟩ : Tag.Hom _ _)) (Tag.hom_ext e)
  choose P i j hP hl hun using fun a : D ↦ exists_coprod T.k a.left.obj.T a.left.property (hle a) n hn
  choose q hq using fun a : D ↦ (hun a T.T hT (c a) a₀).exists
  let d : D := mk _ (bas_inN T.k) (bas_le T.k.1) a₀
  let Q : D → D := fun a ↦ mk (P a) (hP a) ((i a).le_preimage (hle a)) (q a)
  refine acyc_of_coprod d Q (fun a ↦ hom a (Q a) (i a) (hk a) (hq a).1)
    (fun a ↦ hom d (Q a) (j a) le_rfl (hq a).2) fun a b φ ↦ ?_
  obtain ⟨ψ, hψ, hψ'⟩ := hun a (P b) (hl b) (u φ) (j b)
  have e : ψ ≫ q b = q a := by
    refine (hun a T.T hT (c a) a₀).unique ⟨?_, ?_⟩ (hq a)
    · rw [← Category.assoc, hψ.1]; exact hu φ
    · rw [← Category.assoc, hψ.2]; exact (hq b).2
  refine ⟨hom (Q a) (Q b) ψ le_rfl e, ⟨ext _ _ hψ.1, ext _ _ hψ.2⟩, fun χ hχ ↦ ext _ _ ?_⟩
  exact hψ' (u χ) ⟨congrArg u hχ.1, congrArg u hχ.2⟩
end FubiniStudyChowHeightFormula₂.Adr
