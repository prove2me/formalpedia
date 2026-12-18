-- Prove2me | solution 1 for GlobalTheory.Poinc.Eq8.PullComplete.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:39:21.848922+00:00
-- url     : https://prove2.me/submissions/2aed80b6-0e88-4cbf-ab59-0002b3b44e39

import Mathlib
import Definitions.hex_34.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMapOfIsPullDeg
import Definitions.hex_48.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBaseChangeOfKernelInGeneratingOpen
import Definitions.hex_78.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoTransOfSelfPt
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBaseChangeCompletedLocalAbelianLoc
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f2.hex_41.Thm_GlobalTheory_AbLocusOpen_isOpen_abLocus_local
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_AbelianPartLift_main
import Theorems.hex_c2.hex_4d.Thm_GlobalTheory_AdaptedBasis_main
import Theorems.hex_7e.hex_8f.Thm_GlobalTheory_AddClosure_main
import Theorems.hex_71.hex_84.Thm_GlobalTheory_AddCoeff_main
import Theorems.hex_1a.hex_34.Thm_GlobalTheory_AddEig_main
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_BXOf_main
import Theorems.hex_82.hex_00.Thm_GlobalTheory_Balanced_main
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_BaseExpansionExists_main
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_BiextTriv_main
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_BilinCalc_main
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_BoxFamScalar_main
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_CMGeneratorSquareModuli_main
import Theorems.hex_fa.hex_c8.Thm_GlobalTheory_CMGeneratorSquare_main
import Theorems.hex_bd.hex_c8.Thm_GlobalTheory_CharValsFixed_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_67.hex_15.Thm_GlobalTheory_ClosedPol_main
import Theorems.hex_84.hex_39.Thm_GlobalTheory_CompRat_Acts_main
import Theorems.hex_12.hex_e3.Thm_GlobalTheory_CompleteBaseExpansion_main
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_b6.hex_d9.Thm_GlobalTheory_CubNondeg_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_d2.hex_c4.Thm_GlobalTheory_CuspFormEvaluationComplement_main
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_08.hex_b3.Thm_GlobalTheory_DenseFibreIso_main
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_1b.hex_8f.Thm_GlobalTheory_EighthPower_main
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_EpsAct_main
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_EquivDesc_main
import Theorems.hex_ba.hex_06.Thm_GlobalTheory_Ex_AbPartIso_main
import Theorems.hex_ef.hex_ed.Thm_GlobalTheory_Ex_ActPt_main
import Theorems.hex_43.hex_66.Thm_GlobalTheory_Ex_AdicNormSum_main
import Theorems.hex_1b.hex_6c.Thm_GlobalTheory_Ex_IntVal_main
import Theorems.hex_14.hex_f7.Thm_GlobalTheory_Ex_OneGen_main
import Theorems.hex_56.hex_1e.Thm_GlobalTheory_Ex_PrimitiveExpansion_main
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_16.hex_ae.Thm_GlobalTheory_ExactTerm_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_30.hex_15.Thm_GlobalTheory_FibreAct_isGrpPullback_of_iso
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_FiniteBirationalNear_main
import Theorems.hex_3d.hex_c6.Thm_GlobalTheory_FiniteDVRValuation_main
import Theorems.hex_56.hex_c4.Thm_GlobalTheory_FiniteFieldCountEstimate_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_FiniteImage_main
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_FiniteOnePoint_main
import Theorems.hex_49.hex_55.Thm_GlobalTheory_FormalExt_main
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_0a.hex_16.Thm_GlobalTheory_FullExtend_main
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_71.hex_fc.Thm_GlobalTheory_GBasis_main
import Theorems.hex_59.hex_70.Thm_GlobalTheory_GenSpread_lbIso_pull_of_lbIso
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_89.hex_ef.Thm_GlobalTheory_GenericExt_main
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_20.hex_80.Thm_GlobalTheory_GoodReductionUnif_main
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_IntegralCombination_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_67.hex_0d.Thm_GlobalTheory_IotaInj_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_df.hex_ae.Thm_GlobalTheory_IsoLimitIdeal_main
import Theorems.hex_04.hex_91.Thm_GlobalTheory_IsoLimit_main
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_KS_InvField_main
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_KS_ProdLift_main
import Theorems.hex_51.hex_7c.Thm_GlobalTheory_KS_SquareField_main
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_45.hex_16.Thm_GlobalTheory_KeyIota_main
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_KeyOnPol_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_2b.hex_11.Thm_GlobalTheory_LBIsoEnd_lbIso_trans_end
import Theorems.hex_52.hex_09.Thm_GlobalTheory_LabelsAgree_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_LevelVanishing_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LocTriv_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_24.hex_71.Thm_GlobalTheory_LocalWeightUnits_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_e9.hex_8a.Thm_GlobalTheory_MatchTerm_main
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_a1.hex_1c.Thm_GlobalTheory_MulSupp_main
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_MultiplicativeTorusSetting_main
import Theorems.hex_5e.hex_c5.Thm_GlobalTheory_Mum_Canon_isLB
import Theorems.hex_3f.hex_36.Thm_GlobalTheory_Mum_SamePol_refl
import Theorems.hex_1c.hex_88.Thm_GlobalTheory_Mum_unif_baseChange_of_psiUnitOn
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_30.hex_64.Thm_GlobalTheory_NearFibreIso_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_2f.hex_a2.Thm_GlobalTheory_NonzeroClosedFibre_main
import Theorems.hex_a7.hex_1b.Thm_GlobalTheory_NormValuation_main
import Theorems.hex_c1.hex_3d.Thm_GlobalTheory_NotLeSqSup_main
import Theorems.hex_9e.hex_4e.Thm_GlobalTheory_NullExp_main
import Theorems.hex_fb.hex_9c.Thm_GlobalTheory_OneBasis_AdaptedFamily_main
import Theorems.hex_91.hex_4f.Thm_GlobalTheory_OneBasis_Calc_main
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_OneBasis_ModelBasis_main
import Theorems.hex_2a.hex_0b.Thm_GlobalTheory_OneBasis_UnifLoc_main
import Theorems.hex_df.hex_3c.Thm_GlobalTheory_PELOfUnif_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_72.hex_b3.Thm_GlobalTheory_PeriodFormCompare_main
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_PhiValue_main
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_Poinc_Eq8_PullUnif_main
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_29.hex_03.Thm_GlobalTheory_PowerPullback_main
import Theorems.hex_d5.hex_30.Thm_GlobalTheory_PowerTangent_main
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_PsiQuadratic_main
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_PsiScalUnit_main
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PsiWZeroProd_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_0f.hex_60.Thm_GlobalTheory_PullGenG_main
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_ee.hex_d8.Thm_GlobalTheory_PullbackValuation_main
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_2d.hex_ea.Thm_GlobalTheory_QBox_main
import Theorems.hex_bb.hex_ef.Thm_GlobalTheory_QuasiAffineTorus_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_b7.hex_a9.Thm_GlobalTheory_RationalIntegralCoordinates_main
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_RedTotal_main
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_2b.hex_87.Thm_GlobalTheory_SS_OrdTwist_main
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_93.hex_d8.Thm_GlobalTheory_SatLin_main
import Theorems.hex_e9.hex_06.Thm_GlobalTheory_SaturatedNotDvd_main
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a9.hex_69.Thm_GlobalTheory_SecSpread_main
import Theorems.hex_8f.hex_58.Thm_GlobalTheory_SectionsDescent_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_34.hex_c2.Thm_GlobalTheory_SemiAbelianDescent_main
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_84.hex_80.Thm_GlobalTheory_SmoothLimit_main
import Theorems.hex_dd.hex_48.Thm_GlobalTheory_SmoothLocusBaseChange_main
import Theorems.hex_be.hex_a1.Thm_GlobalTheory_SmoothNilLift_main
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_32.hex_2e.Thm_GlobalTheory_SplitChartsField_main
import Theorems.hex_62.hex_95.Thm_GlobalTheory_SpreadLevel_main
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f0.hex_8c.Thm_GlobalTheory_SymExtendDvr_isGrpPullback_of_iso
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_81.hex_53.Thm_GlobalTheory_TauValues_main
import Theorems.hex_fc.hex_f6.Thm_GlobalTheory_TestValuation_main
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_1b.hex_3d.Thm_GlobalTheory_ThetaEigen_main
import Theorems.hex_aa.hex_5e.Thm_GlobalTheory_ThetaIrred_main
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_da.hex_72.Thm_GlobalTheory_ThetaToObj_isGrpPullback_of_iso
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_81.hex_e8.Thm_GlobalTheory_TorusLift_main
import Theorems.hex_8e.hex_34.Thm_GlobalTheory_TorusModel_main
import Theorems.hex_05.hex_fd.Thm_GlobalTheory_TorusQuotLift_main
import Theorems.hex_f0.hex_20.Thm_GlobalTheory_TorusQuotientGlue_main
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_UT_EndBaseChange_main
import Theorems.hex_49.hex_5a.Thm_GlobalTheory_UT_EndTors_main
import Theorems.hex_c4.hex_95.Thm_GlobalTheory_UT_OLinEnd_main
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_UT_OLinTors_main
import Theorems.hex_b8.hex_89.Thm_GlobalTheory_UT_PhiOrder_main
import Theorems.hex_1b.hex_35.Thm_GlobalTheory_UT_PrimPull_main
import Theorems.hex_1b.hex_db.Thm_GlobalTheory_UT_ProdConv_main
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_03.hex_71.Thm_GlobalTheory_UT_PullExp_main
import Theorems.hex_b5.hex_e8.Thm_GlobalTheory_UT_SmallPoint_main
import Theorems.hex_f3.hex_7e.Thm_GlobalTheory_UT_SmallZero_main
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_e8.hex_92.Thm_GlobalTheory_UT_ThetaConstVal_main
import Theorems.hex_d8.hex_5c.Thm_GlobalTheory_UT_TxVal_main
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_UU_BoxSec_main
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_57.hex_f1.Thm_GlobalTheory_UU_Eqv_main
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_UU_ExpExt_main
import Theorems.hex_5c.hex_f9.Thm_GlobalTheory_UU_ExpFUniq_main
import Theorems.hex_ca.hex_e3.Thm_GlobalTheory_UU_FESection_main
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_93.hex_43.Thm_GlobalTheory_UU_IntGen_main
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0b.hex_e5.Thm_GlobalTheory_UU_PointImage_main
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_76.hex_92.Thm_GlobalTheory_UU_RedAdd_main
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_UU_RedOnto_main
import Theorems.hex_e0.hex_e2.Thm_GlobalTheory_UU_SchurConst_main
import Theorems.hex_87.hex_e1.Thm_GlobalTheory_UU_TorPtEx_main
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_UU_Transl_main
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_UU_Weight_main
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_6d.hex_3a.Thm_GlobalTheory_UnitBallVal_main
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_2a.hex_48.Thm_GlobalTheory_WeightTwo_main
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_bc.hex_d3.Thm_GlobalTheory_ZH_LabelKernel_main
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_ZH_SeriesAtPoint_main
import Theorems.hex_81.hex_d9.Thm_GlobalTheory_ZH_SeriesProd_main
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_ZH_Shift_main
import Theorems.hex_be.hex_75.Thm_GlobalTheory_ZH_TestVal_main
import Theorems.hex_9a.hex_9c.Thm_GlobalTheory_ZH_TorusVal_main
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_34.Thm_GlobalTheory_ZH_ValLat_main
import Theorems.hex_65.hex_6f.Thm_GlobalTheory_ZH_WeightBound_main
import Theorems.hex_90.hex_9f.Thm_GlobalTheory_ZH_WeightZeroUnit_main
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Eq8.PullComplete
namespace GlobalTheory.Poinc.Eq8.PullComplete
theorem _root_.solution : ∀ (Z : Scheme.{0}) (G₀ : Over Z) [GrpObj G₀] [IsCommMonObj G₀], IsSemiAbelian G₀ → ∀ (L : LB G₀.left) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (ξ : Sp R ⟶ Z) [IsCommMonObj ((Over.pullback ξ).obj G₀)] (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (U : Unif (maximalIdeal R) D A ((Over.pullback ξ).obj G₀)), LBIso U.LG.L (L.pull (pullback.fst G₀.hom ξ)) → (∀ y, PsiUnitOn D.toPre y (ξ ⁻¹' abLocus G₀)) → ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], GlobalTheory.Mum.Base V → ∀ ψ : R →+* V, IsLocalHom ψ → (∀ w, (jK V ≫ spMap ψ ≫ ξ) w ∈ abLocus G₀) → ∃ (G' : Over (Sp V)) (_ : GrpObj G') (_ : IsCommMonObj G') (D' : DegData V (maximalIdeal V)) (A' : PolAV (Sp (FractionRing V))) (U' : Unif (maximalIdeal V) D' A' G') (gm : G'.left ⟶ G₀.left) (ι : D.toPre.X ≃+ D'.toPre.X), IsSemiAbelian G' ∧ IsGrpPullback G' G₀ (spMap ψ ≫ ξ) gm ∧ LBIso U'.LG.L (L.pull gm) ∧ CoordMap D.toPre D'.toPre ψ ι.toAddMonoidHom ∧ ∀ f : G₀ ⟶ G₀, IsMonHom f → ∃ f' : G' ⟶ G', IsMonHom f' ∧ f'.left ≫ gm = gm ≫ f.left ∧ ∀ m m', EndChar U ((Over.pullback ξ).map f) m → EndChar U' f' m' → ∀ y, ι (m y) = m' (ι y) := by
  intro Z G₀ _ _ hG₀ L R _ _ _ hR ξ _ D A U hL hψ V _ _ _ hV ψ hloc hgen
  have hG : IsSemiAbelian ((Over.pullback ξ).obj G₀) := IsSemiAbelian.pullback ξ G₀ hG₀
  have hpb := isGrpPullback_pullback G₀ ξ
  have hab : ξ ⁻¹' abLocus G₀ = abLocus ((Over.pullback ξ).obj G₀) :=
    Set.ext fun x => abLocus_pullback abLocusOne hG₀ hpb.1 x
  let W : (Sp R).Opens := ⟨ξ ⁻¹' abLocus G₀, by rw [hab]; exact GlobalTheory.AbLocusOpen.isOpen_abLocus_local _ hG⟩
  have hz : (jK V).base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (FractionRing V)) = genericPoint (Sp V) := by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    show Ideal.comap (algebraMap V (FractionRing V)) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective V (FractionRing V))
  have hW : spMap ψ (genericPoint (Sp V)) ∈ W := by
    show ξ (spMap ψ (genericPoint (Sp V))) ∈ abLocus G₀
    rw [← hz]
    have := hgen (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (FractionRing V))
    exact this
  let G := (Over.pullback ξ).obj G₀
  let G' := (Over.pullback (specOf ψ)).obj G
  have hbc : IsMonHom (Iso.refl G').hom := by show IsMonHom (𝟙 G'); infer_instance
  obtain ⟨D', A', hD, U', hP⟩ := GlobalTheory.Mum.unif_baseChange_of_psiUnitOn R hR D A G hG U V hV.1 ψ hloc W hψ hW
    G' (Iso.refl G') hbc
  have hG' : IsSemiAbelian G' := IsSemiAbelian.pullback (specOf ψ) G hG
  let β : G'.left ⟶ G.left := (Iso.refl G').hom.left ≫ pullback.fst G.hom (specOf ψ)
  obtain ⟨hLB, hC, hE⟩ := GlobalTheory.Poinc.Eq8.PullUnif.main R hR G hG D A U V hV G' hG' D' A' U' ψ β hloc (Iso.refl G')
    hbc rfl hD hP
  let gm : G'.left ⟶ G₀.left := β ≫ pullback.fst G₀.hom ξ
  have hβ : IsGrpPullback G' G (specOf ψ) β :=
    ((isGrpPullback_of_iso (Iso.refl G')).comp (isGrpPullback_pullback G (specOf ψ))).congr (Category.id_comp _) rfl
  refine ⟨G', inferInstance, inferInstance, D', A', U', gm, hD.xe.symm, hG', hβ.comp hpb, ?_, hC, ?_⟩
  · exact GlobalTheory.LBIsoEnd.lbIso_trans_end _ _ _ _ U'.LG.isLB (pull_isLB U.LG.isLB β) hLB
      (LBIso.symm (GlobalTheory.GenSpread.lbIso_pull_of_lbIso hL β rfl))
  · intro f hf
    haveI := hf
    have e1 : ((Over.pullback (specOf ψ)).map ((Over.pullback ξ).map f)).left ≫ β =
        β ≫ ((Over.pullback ξ).map f).left := by
      show _ ≫ 𝟙 _ ≫ _ = (𝟙 _ ≫ _) ≫ _
      exact pullback.lift_fst _ _ _
    have e2 : ((Over.pullback ξ).map f).left ≫ pullback.fst G₀.hom ξ = pullback.fst G₀.hom ξ ≫ f.left :=
      pullback.lift_fst _ _ _
    refine ⟨(Over.pullback (specOf ψ)).map ((Over.pullback ξ).map f), inferInstance, ?_, ?_⟩
    · show _ ≫ β ≫ _ = (β ≫ _) ≫ _
      calc _ = (((Over.pullback (specOf ψ)).map ((Over.pullback ξ).map f)).left ≫ β) ≫ pullback.fst G₀.hom ξ :=
            (Category.assoc _ _ _).symm
        _ = (β ≫ ((Over.pullback ξ).map f).left) ≫ pullback.fst G₀.hom ξ := by rw [e1]
        _ = β ≫ (((Over.pullback ξ).map f).left ≫ pullback.fst G₀.hom ξ) := Category.assoc _ _ _
        _ = β ≫ (pullback.fst G₀.hom ξ ≫ f.left) := by rw [e2]
        _ = _ := (Category.assoc _ _ _).symm
    · intro m m' hm hm' y
      exact hE _ _ inferInstance inferInstance e1 m m' hm hm' y
end GlobalTheory.Poinc.Eq8.PullComplete
