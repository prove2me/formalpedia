-- Prove2me | solution 1 for GlobalTheory.GenericDescent.exists_descent_of_galois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:48:52.469687+00:00
-- url     : https://prove2.me/submissions/8320adbc-9b7e-4aec-8b12-3d2fa9ad8e12

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_f7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenImmersionCompStructureEqGeneric
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelFiniteOverModuliModelDescends
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_af.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsGaloisCoverOfIsQProjOver
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_b4.hex_96.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotIsGaloisCoverTrivial
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGenericFibreOpenEmbedding
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_97.hex_b2.Thm_GlobalTheory_CommonField_HomOf_fibre
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_8c.hex_b2.Thm_GlobalTheory_FinEt_IsSplitOfRank_etale
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_FreeQuotient_etale
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_32.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_HasPeriod_unique
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_17.hex_b0.Thm_GlobalTheory_PointQuot_existsUnique_desc
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_2e.hex_2b.Thm_GlobalTheory_Retract_etale
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_6f.hex_07.Thm_GlobalTheory_SecGlue_Can_isPullback
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_59.hex_08.Thm_GlobalTheory_Serre_IsTensor_etale
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_26.hex_63.Thm_GlobalTheory_TUniq_Compat_fibre
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_29.hex_ea.Thm_GlobalTheory_UT_SumV_fibre
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_5a.hex_72.Thm_GlobalTheory_VB_IsMaxSubDeg_unique
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_89.hex_da.Thm_GlobalTheory_ZM_DwModel_isGaloisCover_field
import Theorems.hex_7c.hex_fa.Thm_GlobalTheory_ZM_IsGaloisCover_existsUnique_desc
import Theorems.hex_ac.hex_26.Thm_GlobalTheory_ZM_IsGaloisCover_isPullback
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_87.hex_e3.Thm_GlobalTheory_ZM_exists_isGaloisCover_of_isQProjOver
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_47.hex_fc.Thm_GlobalTheory_isQProjOver_baseChange_and_finite_restrict
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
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
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.ZM
open GlobalTheory GlobalTheory.GenericDescent
namespace GlobalTheory.GenericDescent
theorem _root_.solution {K Fc F' : Type} [Field K] [Field Fc] [Field F'] [Algebra K Fc] [Algebra Fc F']
    [Algebra K F'] [IsScalarTower K Fc F'] [FiniteDimensional K F'] [IsGalois K F']
    {X₀ Y W : Scheme.{0}} (s₀ : X₀ ⟶ Sp K) (pY : Y ⟶ Sp F') (pW : W ⟶ Sp Fc) (hqp : IsQProjOver pY)
    [IsReduced Y] [IsSeparated pY] [IsSeparated pW]
    (jY : pullback s₀ (spMap (algebraMap K F')) ⟶ Y) [IsOpenImmersion jY] [IsDominant jY]
    (hjY : jY ≫ pY = pullback.snd _ _)
    (jW : pullback s₀ (spMap (algebraMap K Fc)) ⟶ W)
    (ρ : (F' ≃ₐ[K] F') → (Y ⟶ Y)) (hρ : ∀ a, ρ a ≫ pY = pY ≫ spMap (a : F' →+* F'))
    (r : (F' ≃ₐ[K] F') → (pullback s₀ (spMap (algebraMap K F')) ⟶ pullback s₀ (spMap (algebraMap K F'))))
    (hr₁ : ∀ a, r a ≫ pullback.fst _ _ = pullback.fst _ _)
    (hr₂ : ∀ a, r a ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (a : F' →+* F'))
    (hρj : ∀ a, jY ≫ ρ a = r a ≫ jY)
    (q : Y ⟶ W) (hq : IsPullback q pY pW (spMap (algebraMap Fc F')))
    (rc : pullback s₀ (spMap (algebraMap K F')) ⟶ pullback s₀ (spMap (algebraMap K Fc)))
    (hrc₁ : rc ≫ pullback.fst _ _ = pullback.fst _ _)
    (hrc₂ : rc ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap (algebraMap Fc F'))
    (hqj : jY ≫ q = rc ≫ jW) :
    ∃ (XK : Scheme.{0}) (sK : XK ⟶ Sp K) (jK : X₀ ⟶ XK) (e : W ⟶ XK),
      IsOpenImmersion jK ∧ jK ≫ sK = s₀ ∧ IsPullback e pW sK (spMap (algebraMap K Fc)) ∧
      jW ≫ e = pullback.fst _ _ ≫ jK ∧
      ∀ (T : Scheme.{0}) [T.IsSeparated] (g : W ⟶ T) (g₀ : X₀ ⟶ T), jW ≫ g = pullback.fst _ _ ≫ g₀ →
        ∃ h : XK ⟶ T, e ≫ h = g ∧ jK ≫ h = g₀ := by
  have hc := DwModel.isGaloisCover_field K F'
  have hcomp : spMap (algebraMap Fc F') ≫ spMap (algebraMap K Fc) = spMap (algebraMap K F') := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hc₁ : ρ 1 = 𝟙 Y := by
    refine ext_of_isDominant_of_isSeparated pY ?_ jY ?_
    · rw [hρ, hc.one, Category.id_comp, Category.comp_id]
    · rw [hρj, Category.comp_id]
      have : r 1 = 𝟙 _ := by
        apply pullback.hom_ext
        · rw [hr₁, Category.id_comp]
        · rw [hr₂, hc.one, Category.comp_id, Category.id_comp]
      rw [this, Category.id_comp]
  have hcm : ∀ a b, ρ (a * b) = ρ a ≫ ρ b := fun a b => by
    refine ext_of_isDominant_of_isSeparated pY ?_ jY ?_
    · rw [Category.assoc, hρ, hρ, reassoc_of% hρ, hc.mul a b]
    · have : r (a * b) = r a ≫ r b := by
        apply pullback.hom_ext
        · rw [Category.assoc, hr₁, hr₁, hr₁]
        · rw [Category.assoc, hr₂, hr₂, reassoc_of% hr₂, hc.mul a b]
      rw [hρj, this, reassoc_of% hρj, hρj, Category.assoc]
  have hinv : ∀ a, ρ a ≫ pY ≫ spMap (algebraMap K F') = pY ≫ spMap (algebraMap K F') := fun a => by
    rw [reassoc_of% hρ, hc.inv]
  have hfree : ∀ (k : Type) [Field k] [IsAlgClosed k] (y : Sp k ⟶ Y) (a : F' ≃ₐ[K] F'), y ≫ ρ a = y → a = 1 := by
    intro k _ _ y a h
    have := hc.finite
    refine (hc.fibre k (y ≫ pY) (y ≫ pY) rfl).unique ?_ ?_
    · rw [Category.assoc, ← hρ, ← Category.assoc, h]
    · rw [hc.one, Category.comp_id]
  have hq' : IsQProjOver (pY ≫ spMap (algebraMap K F')) :=
    (GlobalTheory.isQProjOver_baseChange_and_finite_restrict K F' (algebraMap K F') Y (pY ≫ spMap (algebraMap K F'))).2 pY (RingHom.finite_algebraMap.mpr inferInstance) hqp
  have := hc.finite
  obtain ⟨Q, π, sQ, hπs, hG, -⟩ := exists_isGaloisCover_of_isQProjOver K Y _ _ ρ hq' hc₁ hcm hinv hfree
  have hPB : IsPullback pY π (spMap (algebraMap K F')) sQ := hc.isPullback hG hρ hπs.symm
  have hX : IsGaloisCover _ r (pullback.fst s₀ (spMap (algebraMap K F'))) :=
    hc.of_isPullback (IsPullback.of_hasPullback _ _).flip hr₂ hr₁
  have hXe : ∀ {Z : Scheme.{0}} (u v : X₀ ⟶ Z), pullback.fst s₀ (spMap (algebraMap K F')) ≫ u =
      pullback.fst s₀ (spMap (algebraMap K F')) ≫ v → u = v := fun u v h =>
    (hX.existsUnique_desc (pullback.fst _ _ ≫ v) fun a => by rw [reassoc_of% hr₁ a]).unique h rfl
  obtain ⟨jK, hjK, -⟩ := hX.existsUnique_desc (jY ≫ π) fun a => by rw [← reassoc_of% hρj a, hG.inv]
  have hjK' : pullback.fst s₀ (spMap (algebraMap K F')) ≫ jK = jY ≫ π := hjK
  have hjKs : jK ≫ sQ = s₀ := hXe _ _ (by
    rw [reassoc_of% hjK', hπs, reassoc_of% hjY, pullback.condition])
  have hPB2 : IsPullback jY (pullback.fst _ _) π jK := hG.isPullback hX (fun a => (hρj a).symm) hjK'.symm
  have hjo : IsOpenImmersion jK := by
    have := hG.fin
    have := hG.etale
    have := hG.onto
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hPB2 ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance
  have : FiniteDimensional Fc F' := Module.Finite.of_restrictScalars_finite K _ _
  have : IsGalois Fc F' := IsGalois.tower_top_of_isGalois K Fc F'
  have hcH := DwModel.isGaloisCover_field Fc F'
  have hin : ∀ h : F' ≃ₐ[Fc] F', spMap ((h.restrictScalars K : F' ≃ₐ[K] F') : F' →+* F') ≫
      spMap (algebraMap Fc F') = spMap (algebraMap Fc F') := hcH.inv
  let ρH : (F' ≃ₐ[Fc] F') → (Y ⟶ Y) := fun h => ρ (h.restrictScalars K)
  let rH : (F' ≃ₐ[Fc] F') → _ := fun h => r (h.restrictScalars K)
  have hρH : ∀ h, ρH h ≫ pY = pY ≫ spMap (h : F' →+* F') := fun h => hρ _
  have hrr : ∀ h, rH h ≫ rc = rc := fun h => by
    apply pullback.hom_ext
    · rw [Category.assoc, hrc₁]; exact hr₁ _
    · rw [Category.assoc, hrc₂]
      have e := hr₂ (h.restrictScalars K)
      change r (h.restrictScalars K) ≫ _ ≫ _ = _
      rw [reassoc_of% e, hin]
  have hqinv : ∀ h, ρH h ≫ q = q := fun h => by
    refine ext_of_isDominant_of_isSeparated pW ?_ jY ?_
    · rw [Category.assoc, hq.w, reassoc_of% hρH, hcH.inv]
    · have e := hρj (h.restrictScalars K)
      change jY ≫ ρ (h.restrictScalars K) ≫ q = _
      rw [reassoc_of% e, hqj, ← Category.assoc]
      exact congrArg (· ≫ jW) (hrr h)
  have hqc : IsGaloisCover _ ρH q := hcH.of_isPullback hq.flip hρH hqinv
  have hqe : ∀ {Z : Scheme.{0}} (u v : W ⟶ Z), q ≫ u = q ≫ v → u = v := fun u v h =>
    (hqc.existsUnique_desc (q ≫ v) fun a => by rw [reassoc_of% hqinv a]).unique h rfl
  have hrc : IsGaloisCover _ rH rc := hcH.of_isPullback
    (IsPullback.of_right (by rw [hrc₁, hcomp]; exact IsPullback.of_hasPullback _ _) hrc₂
      (IsPullback.of_hasPullback _ _)).flip (fun h => hr₂ _) hrr
  have hrce : ∀ {Z : Scheme.{0}} (u v : pullback s₀ (spMap (algebraMap K Fc)) ⟶ Z), rc ≫ u = rc ≫ v → u = v :=
    fun u v h => (hrc.existsUnique_desc (rc ≫ v) fun a => by rw [reassoc_of% hrr a]).unique h rfl
  let q' : Y ⟶ pullback sQ (spMap (algebraMap K Fc)) :=
    pullback.lift π (pY ≫ spMap (algebraMap Fc F')) (by rw [Category.assoc, hcomp, hπs])
  have hq'₁ : q' ≫ pullback.fst _ _ = π := pullback.lift_fst _ _ _
  have hq'₂ : q' ≫ pullback.snd _ _ = pY ≫ spMap (algebraMap Fc F') := pullback.lift_snd _ _ _
  have hp' : IsPullback q' pY (pullback.snd _ _) (spMap (algebraMap Fc F')) :=
    IsPullback.of_right (by rw [hq'₁, hcomp]; exact hPB.flip) hq'₂ (IsPullback.of_hasPullback _ _)
  have hq'inv : ∀ h, ρH h ≫ q' = q' := fun h => by
    apply pullback.hom_ext
    · rw [Category.assoc, hq'₁]; exact hG.inv _
    · rw [Category.assoc, hq'₂, reassoc_of% hρH, hcH.inv]
  have hq'c : IsGaloisCover _ ρH q' := hcH.of_isPullback hp'.flip hρH hq'inv
  have hq'e : ∀ {Z : Scheme.{0}} (u v : pullback sQ (spMap (algebraMap K Fc)) ⟶ Z), q' ≫ u = q' ≫ v → u = v :=
    fun u v h => (hq'c.existsUnique_desc (q' ≫ v) fun a => by rw [reassoc_of% hq'inv a]).unique h rfl
  obtain ⟨f, hf, -⟩ := hqc.existsUnique_desc q' hq'inv
  obtain ⟨f', hf', -⟩ := hq'c.existsUnique_desc q hqinv
  have hf₀ : q ≫ f = q' := hf
  have hf₀' : q' ≫ f' = q := hf'
  let ei : W ≅ pullback sQ (spMap (algebraMap K Fc)) :=
    ⟨f, f', hqe _ _ (by rw [reassoc_of% hf₀, hf₀', Category.comp_id]),
      hq'e _ _ (by rw [reassoc_of% hf₀', hf₀, Category.comp_id])⟩
  have hf₂ : f ≫ pullback.snd _ _ = pW := hqe _ _ (by rw [reassoc_of% hf₀, hq'₂, hq.w])
  refine ⟨Q, sQ, jK, f ≫ pullback.fst _ _, hjo, hjKs, ?_, ?_, ?_⟩
  · exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hf₂]⟩ ei rfl hf₂
  · refine hrce _ _ ?_
    rw [← reassoc_of% hqj, reassoc_of% hf₀, hq'₁, reassoc_of% hrc₁, hjK']
  · intro T _ g g₀ hg
    have hinvG : ∀ a, ρ a ≫ q ≫ g = q ≫ g := fun a => by
      refine ext_of_isDominant_of_isSeparated (terminal.from T) (terminal.hom_ext _ _) jY ?_
      rw [reassoc_of% hρj, reassoc_of% hqj, hg, reassoc_of% hrc₁, reassoc_of% hr₁]
    obtain ⟨h, hh, -⟩ := hG.existsUnique_desc (q ≫ g) hinvG
    have hh' : π ≫ h = q ≫ g := hh
    refine ⟨h, hqe _ _ ?_, hXe _ _ ?_⟩
    · rw [Category.assoc, reassoc_of% hf₀, reassoc_of% hq'₁, hh']
    · rw [reassoc_of% hjK', hh', reassoc_of% hqj, hg, reassoc_of% hrc₁]
end GlobalTheory.GenericDescent
