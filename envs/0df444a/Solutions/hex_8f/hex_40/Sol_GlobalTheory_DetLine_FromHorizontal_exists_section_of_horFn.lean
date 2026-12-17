-- Prove2me | solution 1 for GlobalTheory.DetLine.FromHorizontal.exists_section_of_horFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:21:13.245789+00:00
-- url     : https://prove2.me/submissions/475432a3-0c06-4eaa-8f30-366354d0a4cd

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHolFrames
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigFrameMatch
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPtCompClosedPoint
import Definitions.hex_59.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalGenericFibreAffineFrameCover
import Definitions.hex_72.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H0NeBotOfHorizontalFunction
import Definitions.hex_1a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalEquationComplexPoints
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlat
import Definitions.hex_b0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonvanishingDetLineSectionOfHorizontal
import Theorems.hex_1e.hex_db.Thm_GlobalTheory_DetLine_FromHorizontal_exists_pullFr
import Theorems.hex_6d.hex_c1.Thm_GlobalTheory_DetLine_FromHorizontal_hor_factor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_35.hex_33.Thm_GlobalTheory_CentredPlace_exists_extension
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_ClosedPol_spMap_comp
import Theorems.hex_59.hex_19.Thm_GlobalTheory_CompRat_FixedConst_exists_section
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_ConjPermutes_spMap_comp
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_CxPts_ev_eq
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_28.hex_8a.Thm_GlobalTheory_DetExtendZero_exists_extension
import Theorems.hex_2a.hex_c4.Thm_GlobalTheory_DetExtendZero_spMap_comp
import Theorems.hex_be.hex_1b.Thm_GlobalTheory_DetLine_EigParts_eigFrame_match
import Theorems.hex_d5.hex_42.Thm_GlobalTheory_DetLine_FromGeneric_exists_section
import Theorems.hex_58.hex_ca.Thm_GlobalTheory_DetLine_FromGeneric_factor_comp
import Theorems.hex_5b.hex_79.Thm_GlobalTheory_DetLine_FromGeneric_factor_spec
import Theorems.hex_e4.hex_43.Thm_GlobalTheory_DetLine_FromGeneric_genPt_eq
import Theorems.hex_05.hex_26.Thm_GlobalTheory_DetLine_exists_chg
import Theorems.hex_7f.hex_51.Thm_GlobalTheory_DetLine_frameCover_gen
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_62.hex_ad.Thm_GlobalTheory_Ex_PhiOp_factor_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_48.hex_a4.Thm_GlobalTheory_ExtLB_exists_extension
import Theorems.hex_75.hex_92.Thm_GlobalTheory_ExtendLineBundle_algebraMap_germ
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_FamSiegel_exists_extension
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_FamilyModel_spMap_comp
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_FlatNorm_exists_generates
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_FrameCmp_spMap_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_c9.hex_ce.Thm_GlobalTheory_Frames_ChgBC_spMap_id
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d6.hex_86.Thm_GlobalTheory_Frames_Model_spMap_id
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_GenLimit_exists_section
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_GenericExt_exists_extension
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_GenericSpread_spMap_comp
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_89.hex_55.Thm_GlobalTheory_HomIntegral_exists_extension
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_c9.hex_62.Thm_GlobalTheory_KS_Exist_ev_eq
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_KS_KerZero_spMap_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_LN_ArcExtends_exists_extension
import Theorems.hex_e4.hex_ae.Thm_GlobalTheory_LaurentConst_exists_extension
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_61.hex_1a.Thm_GlobalTheory_LevelTheta_spMap_comp
import Theorems.hex_79.hex_92.Thm_GlobalTheory_LevelTheta_spMap_id
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_df.hex_a3.Thm_GlobalTheory_MomPlace_exists_extension
import Theorems.hex_86.hex_f7.Thm_GlobalTheory_MorAlgIdeal_exists_section
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_MorAlg_exists_section
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_12.hex_74.Thm_GlobalTheory_NeutralLevel_exists_extension
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_NormalCubeExt_exists_extension
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_43.hex_80.Thm_GlobalTheory_PelTangent_spMap_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_58.hex_40.Thm_GlobalTheory_PolSpread_spMap_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_09.hex_31.Thm_GlobalTheory_PowerExtensionEvaluation_exists_extension
import Theorems.hex_70.hex_e3.Thm_GlobalTheory_PrimSec_exists_extension
import Theorems.hex_d2.hex_1d.Thm_GlobalTheory_PrimeSection_algebraMap_germ
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_54.hex_b7.Thm_GlobalTheory_PsiScalUnit_ev_eq
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_RedPts_spMap_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_eb.hex_40.Thm_GlobalTheory_SS_LawDef_exists_section
import Theorems.hex_56.hex_50.Thm_GlobalTheory_SS_LiftTorus_exists_section
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_c8.hex_56.Thm_GlobalTheory_SS_StalkGlue_exists_section
import Theorems.hex_b1.hex_9f.Thm_GlobalTheory_SS_StrictGrp_exists_section
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SemiAbelianDescent_exists_section
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_8b.hex_a7.Thm_GlobalTheory_ShFam_HolFrames_exists_affine_holFrames
import Theorems.hex_3e.hex_f9.Thm_GlobalTheory_ShFam_HolFrames_valR_eq_germ
import Theorems.hex_3b.hex_ab.Thm_GlobalTheory_ShFam_Hor_Mark_HolAt_congr
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_0e.hex_d1.Thm_GlobalTheory_ShFam_Hor_Sec_exists_extension
import Theorems.hex_a2.hex_17.Thm_GlobalTheory_ShFam_Hor_Sec_holSec_ne_bot
import Theorems.hex_d5.hex_c2.Thm_GlobalTheory_ShFam_Hor_Sec_inner_iff
import Theorems.hex_44.hex_92.Thm_GlobalTheory_ShFam_Hor_Sec_logGrowth_inv
import Theorems.hex_11.hex_65.Thm_GlobalTheory_ShFam_Hor_exists_generates
import Theorems.hex_73.hex_93.Thm_GlobalTheory_ShFam_OpenReg_spMap_comp
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_SiegelComparison_exists_section
import Theorems.hex_7a.hex_ce.Thm_GlobalTheory_SiegelFromSharp_spMap_id
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_Specialise_HasCoords_spMap_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c5.hex_cd.Thm_GlobalTheory_Specialise_exists_extension
import Theorems.hex_15.hex_8d.Thm_GlobalTheory_SplitReduction_spMap_comp
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SpreadLevel_exists_extension
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_18.hex_b3.Thm_GlobalTheory_T_H0_ne_bot_of_holSec_ne_bot
import Theorems.hex_9b.hex_85.Thm_GlobalTheory_T_complexPoints_nonempty_dense_variety
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaCrit_spMap_comp
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_TopOfFamily_exists_section
import Theorems.hex_07.hex_89.Thm_GlobalTheory_TopOfFamily_spMap_comp
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_TorsionSections_exists_section
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3b.hex_8b.Thm_GlobalTheory_TorusConst_ev_eq
import Theorems.hex_27.hex_fd.Thm_GlobalTheory_TorusConst_exists_extension
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_TorusExtBaseChange_exists_extension
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_6b.hex_b1.Thm_GlobalTheory_UnitTheta_exists_section
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_WeightPoint_exists_section
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_c1.hex_45.Thm_GlobalTheory_ZH_PowSec_spMap_id
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_ZH_TestMap_spMap_comp
import Theorems.hex_7d.hex_7f.Thm_GlobalTheory_ZH_TorsionSection_exists_section
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_ZM_FamOf_exists_section
import Theorems.hex_f5.hex_a2.Thm_GlobalTheory_ZM_FamOf_spMap_id
import Theorems.hex_fd.hex_45.Thm_GlobalTheory_ZM_FamilyScheme_exists_section
import Theorems.hex_f4.hex_6f.Thm_GlobalTheory_ZM_FamilyScheme_spMap_id
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_ZM_GenericDim_exists_extension
import Theorems.hex_d6.hex_b9.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_comp
import Theorems.hex_dd.hex_c2.Thm_GlobalTheory_ZM_GoodFibre_spMap_id
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_7f.hex_e8.Thm_GlobalTheory_ZM_UnivProp_spMap_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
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
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open Formalism.L2.Pj GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.DetLine.FromGeneric GlobalTheory.ShFam.Hor.Sec
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.FromHorizontal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {V : Set (gen Y)} {τ : E →+* ℂ} {e : c.F →+* ℂ}
namespace GlobalTheory.DetLine.FromHorizontal
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (τ : E →+* ℂ) (e : c.F →+* ℂ) (h : CxFr Y e → ℂ) (B : GlobalTheory.ProjVar.Var c.F) (io : B.X ⟶ gen Y) (V : Set (gen Y)), IsOpenImmersion io → Set.range io = V → io ≫ genStr Y = B.str → τ (H.rt : E) = H.rt0 → HorFn τ h → ∃ σb : RuleY Y, SecY Y V τ σb ∧ NzY Y V τ σb := by
  intro E _ _ _ H D l Xo c O _ β Y τ e h B io V hio hV hs hτ hh
  obtain ⟨W, hW, φ, fr, a, hy, hφ, ha, hv, hf⟩ :=
    GlobalTheory.ShFam.HolFrames.exists_affine_holFrames E H D l Xo c O β Y e B io hio hs
  let sp (y : B.X) : Sp Γ(B.X, W y) ⟶ B.X := (hW y).fromSpec
  have hr {T : Scheme.{0}} (x : T ⟶ B.X) : Set.range (x ≫ io) ⊆ V := by
    rintro _ ⟨z, rfl⟩
    rw [← hV, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  choose bv bw hb hm using fun y =>
    (EigParts.eigFrame_match E H D l Xo c O β Y τ hτ V _ (φ y) (sp y ≫ io) (hφ y) (hr _) (fr y)).1
  let b (y : B.X) : Fr Y V τ Γ(B.X, W y) := ⟨sp y ≫ io, bv y, bw y, _, hb y⟩
  let gm {U : B.X.Opens} {z : B.X} (hz : z ∈ U) : Γ(B.X, U) →+* B.X.presheaf.stalk z := (B.X.presheaf.germ U z hz).hom
  have hloc {y z : B.X} (hz : z ∈ W y) : locPt B.X z ≫ io = spMap (gm hz) ≫ (b y).1 := by
    rw [← Category.assoc]
    exact congrArg (· ≫ io) ((hW y).fromSpecStalk_eq_fromSpecStalk hz).symm
  choose ev ew he _ using fun z => exists_pullFr (gm (hy z)) (b z) (hloc (hy z))
  let fz (z : B.X) : Fr Y V τ (B.X.presheaf.stalk z) := ⟨locPt B.X z ≫ io, ev z, ew z, he z⟩
  have hgen (z : B.X) : genPt B.X ≫ io = spMap (algebraMap _ B.X.functionField) ≫ (fz z).1 := by
    rw [genPt_eq z, Category.assoc]
  obtain ⟨v₀, w₀, ⟨j₀, h₀⟩, -⟩ := exists_pullFr _ (fz (genericPoint B.X)) (hgen _)
  let a₀ : Fr Y V τ B.X.functionField := ⟨genPt B.X ≫ io, v₀, w₀, j₀, h₀⟩
  choose ε hε using fun z => (factor_spec _ (fz z) a₀ (hgen z)).1
  have hu {y z : B.X} (hz : z ∈ W y) : IsUnit (factor (gm hz) (b y) (fz z)) := (factor_spec _ _ _ (hloc hz)).1
  have hk (y : B.X) : a₀.1 = spMap (fnOf (W y) (gen_mem (hy y))) ≫ (b y).1 := hloc (gen_mem (hy y))
  choose δ hδ using fun y => (factor_spec _ (b y) a₀ (hk y)).1
  have hδε {y z : B.X} (hz : z ∈ W y) : (δ y : B.X.functionField) =
      ε z * algebraMap _ B.X.functionField (factor (gm hz) (b y) (fz z)) := by
    rw [hδ, hε, ← factor_comp _ _ _ _ _ (hloc hz) (hgen z)]
    congr 1
    exact (RingHom.ext fun r => algebraMap_germ hz r).symm
  have hg {y z : B.X} (hz : z ∈ W y) : germOf z (ε z)⁻¹ = germOf z (δ y)⁻¹ := by
    rw [germOf_eq_iff, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_div_inv, ← inv_div, hδε hz,
      mul_div_cancel_left₀ _ (ε z).ne_zero]
    exact UnitAt.inv ⟨_, hu hz, rfl⟩
  let Dv : B.Dv := show cartierGroup B.X from ⟨fun z => germOf z (ε z)⁻¹, fun y => ⟨W y, hy y, (δ y)⁻¹, fun z hz => hg hz⟩⟩
  have hD (y : B.X) (z : B.X) (hz : z ∈ W y) : Dv.IsEqn z (δ y)⁻¹ := hg hz
  obtain ⟨hne, hd⟩ := GlobalTheory.T.complexPoints_nonempty_dense_variety c.F B e
  have hA := hd (io ⁻¹ᵁ (genBd Y).compl) (by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Y.jQ_dense.inter_open_nonempty _ io.isOpenEmbedding.isOpen_range
      ⟨_, genericPoint B.X, rfl⟩
    exact ⟨z, fun hb => hb hz⟩)
  let R := AnRead.all B.str e B.dim
  choose u hu₁ he₁ using fun y => exists_extension R io hA (isOpen_ptsIn (W y)) (fun z _ => ha y z) (hf y) hh.2.2.1 hh.2.2.2
  choose u' hu' he' using fun y => exists_extension R io hA (isOpen_ptsIn (W y)) (fun z _ => ha y z) (hf y)
    (h := fun a => (h a)⁻¹) (fun V _ _ _ B a hB ha hi => (hh.2.2.1 V B a hB ha hi).inv fun b hb => hh.1 _ (hi b hb))
    (logGrowth_inv hh.2.2.2)
  have h0 (y) (z) (hz : z ∈ ptsIn _ _ (io ⁻¹ᵁ (genBd Y).compl)) : h (a y z) ≠ 0 :=
    hh.1 _ ((inner_iff (ha y z)).2 hz)
  have htr (y y') (U : B.X.Opens) (r : Γ(B.X, U))
      (hr : ∀ hU, fnOf U hU r = (δ y' : B.X.functionField) / (δ y : B.X.functionField)) (p : CxPts B.str e)
      (h₁ : p ∈ ptsIn _ _ (W y)) (h₂ : p ∈ ptsIn _ _ (W y')) (h₃ : p ∈ ptsIn _ _ U)
      (hz : p ∈ ptsIn _ _ (io ⁻¹ᵁ (genBd Y).compl)) : h (a y p) = CxPts.ev _ _ U r p * h (a y' p) := by
    let z : B.X := p.1 (IsLocalRing.closedPoint ℂ)
    let χ : B.X.presheaf.stalk z →+* ℂ := (Scheme.stalkClosedPointTo (R := .of ℂ) p.1).hom
    have hχ {U : B.X.Opens} (h : p ∈ ptsIn _ _ U) : χ.comp (gm (mem_ptsIn.1 h)) = evHom h :=
      (congrArg CommRingCat.Hom.hom (HolFrames.valR_eq_germ p.1 U h)).symm
    have hp : p.1 ≫ io = spMap χ ≫ (fz z).1 := by
      rw [← Category.assoc]
      exact congrArg (· ≫ io) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := CommRingCat.of ℂ) p.1).symm
    have hq {y : B.X} (h : p ∈ ptsIn _ _ (W y)) : p.1 ≫ io = spMap (evHom h) ≫ (b y).1 := by
      rw [← hχ, DetExtendZero.spMap_comp, Category.assoc, ← hloc, hp]
    obtain ⟨v, w, k, e₁, m⟩ := exists_pullFr _ (b y) (hq h₁)
    obtain ⟨v', w', k', e₂, m'⟩ := exists_pullFr _ (b y') (hq h₂)
    rw [hor_factor hτ hh ((inner_iff (ha y' p)).2 hz) (Subtype.ext ((ha y' p).trans (ha y p).symm))
      (f := ⟨_, v', w', k'⟩) (f' := ⟨_, v, w, k⟩) (ha y' p).symm (ha y p).symm
      (m' _ _ (hm y') (hv y' p h₂)) (m _ _ (hm y) (hv y p h₁))]
    congr 1
    have e₃ := factor_comp (evHom h₂) (RingHom.id ℂ) (b y') ⟨_, v', w', k'⟩ ⟨_, v, w, k⟩ (hq h₂)
      (by rw [DetExtendZero.spMap_id, Category.id_comp])
    rw [e₂, map_one, _root_.mul_one, RingHom.id_comp, ← hχ,
      factor_comp _ χ _ (fz z) ⟨_, v, w, k⟩ (hloc (mem_ptsIn.1 h₂)) hp] at e₃
    rw [← hχ, factor_comp _ χ _ (fz z) ⟨_, v, w, k⟩ (hloc (mem_ptsIn.1 h₁)) hp] at e₁
    have e₄ : factor (gm (mem_ptsIn.1 h₂)) (b y') (fz z) =
        factor (gm (mem_ptsIn.1 h₁)) (b y) (fz z) * gm (mem_ptsIn.1 h₃) r := by
      refine IsFractionRing.injective (B.X.presheaf.stalk z) B.X.functionField (mul_left_cancel₀ (ε z).ne_zero ?_)
      rw [map_mul, ← _root_.mul_assoc, ← hδε, ← hδε]
      erw [algebraMap_germ]
      rw [hr, mul_div_cancel₀ _ (δ y).ne_zero]
    rw [← e₃, e₄, map_mul, ← _root_.mul_assoc, e₁, _root_.one_mul, ev_eq h₃, ← hχ]
    rfl
  obtain ⟨s, hs⟩ := exists_generates B Dv
    (GlobalTheory.T.H0_ne_bot_of_holSec_ne_bot c.F B _ R _ (holSec_ne_bot hA _ W (fun y => (δ y)⁻¹) hy hD u hu₁
      (fun y z hz => by rw [he₁ y hz]; exact h0 y z hz.2) fun y y' r hr' z hz => by
        have hz' := mem_ptsIn_inf.1 hz.1
        rw [he₁ y ⟨hz'.1, hz.2⟩, he₁ y' ⟨hz'.2, hz.2⟩]
        exact htr y y' _ r (fun hU => by
          rw [hr', Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_div_inv]) z hz'.1 hz'.2 hz.1 hz.2))
    (GlobalTheory.T.H0_ne_bot_of_holSec_ne_bot c.F B _ R _ (holSec_ne_bot hA _ W δ hy (fun y y' hy => inv_inv (δ y) ▸ (hD y y' hy).neg) u' hu'
      (fun y z hz => by rw [he' y hz]; exact inv_ne_zero (h0 y z hz.2)) fun y y' r hr' z hz => by
        have hz' := mem_ptsIn_inf.1 hz.1
        rw [he' y ⟨hz'.1, hz.2⟩, he' y' ⟨hz'.2, hz.2⟩]
        rw [eq_mul_inv_iff_mul_eq₀ (h0 y' z hz.2), htr y' y _ r hr' z hz'.2 hz'.1 hz.1 hz.2, _root_.mul_comm,
          mul_inv_cancel_right₀ (h0 y z hz.2)]))
  obtain ⟨σ, h1, h2, -⟩ := exists_section E H l c _ _ Y.t (genι Y) (genStr Y) τ D.p D.q B.X io V hio hV
    (hV ▸ frameCover_gen E H D l Xo c O β Y io.opensRange τ hτ) j₀ v₀ w₀ s h₀ fun z => by
      obtain ⟨j, hj⟩ := he z
      obtain ⟨-, M, N, hc⟩ := exists_chg _ hj h₀ (hgen z)
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (show Dv.IsEqn z (ε z)⁻¹ from rfl).generatesAt_iff.1 (hs z)
      refine ⟨j, ev z, ew z, M, N, t, hj, hc, ?_⟩
      rw [(factor_spec _ (fz z) a₀ (hgen z)).2 M N hc, ← hε, ht, Units.val_inv_eq_inv_val]
      have := (ε z).ne_zero
      field_simp
  exact ⟨σ, h1, h2⟩
end GlobalTheory.DetLine.FromHorizontal
