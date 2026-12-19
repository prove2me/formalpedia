-- Prove2me | solution 1 for GlobalTheory.UCanon.FamFrom.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:29:04.527381+00:00
-- url     : https://prove2.me/submissions/781177a6-b0fb-4cb9-8934-da8e9aa18fbc

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GensOfPsiUnitOn
import Definitions.hex_3b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataNsmulRescaleKeepsLawsStatement
import Definitions.hex_96.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianPelUniformisationOfNormStatement
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_de.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordFamilyFromRegularBaseCoordinates
import Theorems.hex_5d.hex_77.Thm_GlobalTheory_UCanon_FamFrom_isPullDeg_rescale_inv
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_AbelianPartLift_main
import Theorems.hex_c2.hex_4d.Thm_GlobalTheory_AdaptedBasis_main
import Theorems.hex_7e.hex_8f.Thm_GlobalTheory_AddClosure_main
import Theorems.hex_71.hex_84.Thm_GlobalTheory_AddCoeff_main
import Theorems.hex_1a.hex_34.Thm_GlobalTheory_AddEig_main
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_d6.Thm_GlobalTheory_AdditiveBiext_main
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_ArcBaseChange_main
import Theorems.hex_7a.hex_26.Thm_GlobalTheory_ArcLieCompare_main
import Theorems.hex_9d.hex_9a.Thm_GlobalTheory_ArcOrder_main
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_6a.hex_b1.Thm_GlobalTheory_AuxiliaryLemmaFirst_main
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_BXOf_main
import Theorems.hex_82.hex_00.Thm_GlobalTheory_Balanced_main
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_BaseExpansionExists_main
import Theorems.hex_e9.hex_15.Thm_GlobalTheory_BdDim_IsAbPart_trans
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_BetaAdd_main
import Theorems.hex_c5.hex_05.Thm_GlobalTheory_BiextSignTwist_main
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_BiextTriv_main
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_BilinCalc_main
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_BoxFamScalar_main
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_CMGeneratorSquareModuli_main
import Theorems.hex_fa.hex_c8.Thm_GlobalTheory_CMGeneratorSquare_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_ChartCmp_FrameRatio_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_67.hex_15.Thm_GlobalTheory_ClosedPol_main
import Theorems.hex_03.hex_83.Thm_GlobalTheory_ClosingLemmaSecond_main
import Theorems.hex_84.hex_39.Thm_GlobalTheory_CompRat_Acts_main
import Theorems.hex_1b.hex_e3.Thm_GlobalTheory_CompanionTheory_AffAcyc_main
import Theorems.hex_88.hex_03.Thm_GlobalTheory_CompanionTheory_Descent_Acyc_congr
import Theorems.hex_09.hex_97.Thm_GlobalTheory_CompanionTheory_NerveCoh_CoD_key
import Theorems.hex_12.hex_e3.Thm_GlobalTheory_CompleteBaseExpansion_main
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ConstTanFormal_main
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_ConstTanRed_main
import Theorems.hex_9d.hex_cf.Thm_GlobalTheory_ConvOfProd_main
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_b6.hex_d9.Thm_GlobalTheory_CubNondeg_main
import Theorems.hex_b8.hex_4b.Thm_GlobalTheory_CubeLift_Reduces_even
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_d2.hex_c4.Thm_GlobalTheory_CuspFormEvaluationComplement_main
import Theorems.hex_10.hex_85.Thm_GlobalTheory_DDataGens_main
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_24.hex_27.Thm_GlobalTheory_DegActCheck_halfUnit_add_star
import Theorems.hex_08.hex_b3.Thm_GlobalTheory_DenseFibreIso_main
import Theorems.hex_35.hex_ee.Thm_GlobalTheory_DenseSec_key
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_1b.hex_8f.Thm_GlobalTheory_EighthPower_main
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_EpsAct_main
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_EquivDesc_main
import Theorems.hex_7f.hex_cc.Thm_GlobalTheory_EtaleFinitePiece_main
import Theorems.hex_e5.hex_ca.Thm_GlobalTheory_EvenCub_Rep_pull
import Theorems.hex_ba.hex_06.Thm_GlobalTheory_Ex_AbPartIso_main
import Theorems.hex_ef.hex_ed.Thm_GlobalTheory_Ex_ActPt_main
import Theorems.hex_43.hex_66.Thm_GlobalTheory_Ex_AdicNormSum_main
import Theorems.hex_1b.hex_6c.Thm_GlobalTheory_Ex_IntVal_main
import Theorems.hex_14.hex_f7.Thm_GlobalTheory_Ex_OneGen_main
import Theorems.hex_56.hex_1e.Thm_GlobalTheory_Ex_PrimitiveExpansion_main
import Theorems.hex_16.hex_ae.Thm_GlobalTheory_ExactTerm_main
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_2d.hex_77.Thm_GlobalTheory_ExpansionTotal_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_ec.hex_f1.Thm_GlobalTheory_FJZero_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_45.hex_5a.Thm_GlobalTheory_FibreDense_main
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_FiniteBirationalNear_main
import Theorems.hex_3d.hex_c6.Thm_GlobalTheory_FiniteDVRValuation_main
import Theorems.hex_56.hex_c4.Thm_GlobalTheory_FiniteFieldCountEstimate_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_FiniteImage_main
import Theorems.hex_ca.hex_d9.Thm_GlobalTheory_FiniteLocalCompleteness_main
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_FiniteOnePoint_main
import Theorems.hex_04.hex_3c.Thm_GlobalTheory_FiniteTorsLift_main
import Theorems.hex_d5.hex_f0.Thm_GlobalTheory_FlagLocal_Same_pull
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_49.hex_55.Thm_GlobalTheory_FormalExt_main
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_0a.hex_16.Thm_GlobalTheory_FullExtend_main
import Theorems.hex_71.hex_fc.Thm_GlobalTheory_GBasis_main
import Theorems.hex_fd.hex_3e.Thm_GlobalTheory_GaugeAdjoint_main
import Theorems.hex_a2.hex_a6.Thm_GlobalTheory_GenEqual_key
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_bd.hex_cd.Thm_GlobalTheory_GenericCross_main
import Theorems.hex_89.hex_ef.Thm_GlobalTheory_GenericExt_main
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7e.hex_52.Thm_GlobalTheory_GeomConnDesc_gen
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_20.hex_80.Thm_GlobalTheory_GoodReductionUnif_main
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_03.hex_81.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HostConjugateIdeal_Level_Dvd_trans
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ce.hex_c2.Thm_GlobalTheory_IntFam_CoordPow_main
import Theorems.hex_d2.hex_6f.Thm_GlobalTheory_IntFam_TermLift_main
import Theorems.hex_5a.hex_1d.Thm_GlobalTheory_IntSeries_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_IntegralCombination_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_67.hex_0d.Thm_GlobalTheory_IotaInj_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_df.hex_ae.Thm_GlobalTheory_IsoLimitIdeal_main
import Theorems.hex_04.hex_91.Thm_GlobalTheory_IsoLimit_main
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_KS_InvField_main
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_KS_ProdLift_main
import Theorems.hex_51.hex_7c.Thm_GlobalTheory_KS_SquareField_main
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_45.hex_16.Thm_GlobalTheory_KeyIota_main
import Theorems.hex_f8.hex_74.Thm_GlobalTheory_KeyOnPol_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_52.hex_09.Thm_GlobalTheory_LabelsAgree_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_LevelVanishing_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_ad.hex_13.Thm_GlobalTheory_LinearMapDifferenceFormula_main
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LocTriv_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_40.hex_29.Thm_GlobalTheory_LocalPullGen_main
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_24.hex_71.Thm_GlobalTheory_LocalWeightUnits_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_e9.hex_8a.Thm_GlobalTheory_MatchTerm_main
import Theorems.hex_bb.hex_51.Thm_GlobalTheory_MixedCross_main
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_a1.hex_1c.Thm_GlobalTheory_MulSupp_main
import Theorems.hex_5a.hex_7b.Thm_GlobalTheory_MultiplicativeTorusSetting_main
import Theorems.hex_40.hex_41.Thm_GlobalTheory_MumInt_main
import Theorems.hex_40.hex_a2.Thm_GlobalTheory_MumMult_main
import Theorems.hex_9b.hex_b0.Thm_GlobalTheory_MumSec_main
import Theorems.hex_54.hex_df.Thm_GlobalTheory_MumUniq_main
import Theorems.hex_39.hex_89.Thm_GlobalTheory_Mum_CarriedCubeGen_CTriv_congr
import Theorems.hex_cd.hex_78.Thm_GlobalTheory_Mum_ClosedFibreImm_main
import Theorems.hex_cd.hex_75.Thm_GlobalTheory_Mum_CubeCarried_CTriv_congr
import Theorems.hex_29.hex_14.Thm_GlobalTheory_Mum_EtalePull_main
import Theorems.hex_de.hex_6d.Thm_GlobalTheory_Mum_FactorSym_main
import Theorems.hex_4e.hex_7f.Thm_GlobalTheory_Mum_FlatMul_main
import Theorems.hex_3b.hex_e8.Thm_GlobalTheory_Mum_GenericEnd_main
import Theorems.hex_ba.hex_08.Thm_GlobalTheory_Mum_KeepsIota_main
import Theorems.hex_67.hex_75.Thm_GlobalTheory_Mum_MixTwo_main
import Theorems.hex_00.hex_5d.Thm_GlobalTheory_Mum_ModelSection_main
import Theorems.hex_aa.hex_41.Thm_GlobalTheory_Mum_RatConst_main
import Theorems.hex_f6.hex_79.Thm_GlobalTheory_Mum_SecMove_Intertwine_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_Mum_TensData_main
import Theorems.hex_c0.hex_13.Thm_GlobalTheory_Mum_Two_ActPull_main
import Theorems.hex_81.hex_4d.Thm_GlobalTheory_Mum_Two_KeyDvr_main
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
import Theorems.hex_72.hex_b3.Thm_GlobalTheory_PeriodFormCompare_main
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_PhiValue_main
import Theorems.hex_a6.hex_2e.Thm_GlobalTheory_PointLawsEdge_main
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_51.hex_79.Thm_GlobalTheory_PowDegData_main
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_29.hex_03.Thm_GlobalTheory_PowerPullback_main
import Theorems.hex_d5.hex_30.Thm_GlobalTheory_PowerTangent_main
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_d0.hex_03.Thm_GlobalTheory_PsiCoordLocal_main
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_PsiCoordRescaleLocal_main
import Theorems.hex_70.hex_ba.Thm_GlobalTheory_PsiDoubleCoord_main
import Theorems.hex_e0.hex_91.Thm_GlobalTheory_PsiEvenBox_main
import Theorems.hex_ee.hex_af.Thm_GlobalTheory_PsiFourth_key
import Theorems.hex_c7.hex_f4.Thm_GlobalTheory_PsiFourth_main
import Theorems.hex_58.hex_9b.Thm_GlobalTheory_PsiQuadratic_main
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_PsiScalUnit_main
import Theorems.hex_15.hex_55.Thm_GlobalTheory_PsiTauCoordRel_main
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PsiWZeroProd_main
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_d3.hex_74.Thm_GlobalTheory_PullExpInt_main
import Theorems.hex_cf.hex_26.Thm_GlobalTheory_PullExpLoc_main
import Theorems.hex_0f.hex_60.Thm_GlobalTheory_PullGenG_main
import Theorems.hex_de.hex_3a.Thm_GlobalTheory_PullInt_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_47.hex_e8.Thm_GlobalTheory_PullNonzero_main
import Theorems.hex_ee.hex_d8.Thm_GlobalTheory_PullbackValuation_main
import Theorems.hex_2d.hex_ea.Thm_GlobalTheory_QBox_main
import Theorems.hex_64.hex_ec.Thm_GlobalTheory_QValPull_main
import Theorems.hex_bb.hex_ef.Thm_GlobalTheory_QuasiAffineTorus_main
import Theorems.hex_66.hex_0a.Thm_GlobalTheory_RatioVal_main
import Theorems.hex_b7.hex_a9.Thm_GlobalTheory_RationalIntegralCoordinates_main
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_RedTotal_main
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_2b.hex_87.Thm_GlobalTheory_SS_OrdTwist_main
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_93.hex_d8.Thm_GlobalTheory_SatLin_main
import Theorems.hex_e9.hex_06.Thm_GlobalTheory_SaturatedNotDvd_main
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a9.hex_69.Thm_GlobalTheory_SecSpread_main
import Theorems.hex_8f.hex_58.Thm_GlobalTheory_SectionsDescent_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_34.hex_c2.Thm_GlobalTheory_SemiAbelianDescent_main
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_b0.hex_58.Thm_GlobalTheory_ShFam_TieUp_main
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_84.hex_80.Thm_GlobalTheory_SmoothLimit_main
import Theorems.hex_dd.hex_48.Thm_GlobalTheory_SmoothLocusBaseChange_main
import Theorems.hex_be.hex_a1.Thm_GlobalTheory_SmoothNilLift_main
import Theorems.hex_32.hex_2e.Thm_GlobalTheory_SplitChartsField_main
import Theorems.hex_62.hex_95.Thm_GlobalTheory_SpreadLevel_main
import Theorems.hex_66.hex_37.Thm_GlobalTheory_SqGlue_main
import Theorems.hex_07.hex_fe.Thm_GlobalTheory_SqUnifCoord_main
import Theorems.hex_24.hex_0a.Thm_GlobalTheory_SquareSectionWeightZero_main
import Theorems.hex_40.hex_90.Thm_GlobalTheory_SymExtend_main
import Theorems.hex_ef.hex_3d.Thm_GlobalTheory_SymLin_main
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_15.hex_34.Thm_GlobalTheory_T_degenerationDataNsmulRescale_keeps_laws
import Theorems.hex_77.hex_e5.Thm_GlobalTheory_T_exists_semiAbelian_pelUniformisation_of_norm
import Theorems.hex_81.hex_53.Thm_GlobalTheory_TauValues_main
import Theorems.hex_d3.hex_02.Thm_GlobalTheory_TensBalLat_main
import Theorems.hex_60.hex_46.Thm_GlobalTheory_TensBal_SpanPf_main
import Theorems.hex_2a.hex_fe.Thm_GlobalTheory_TensBimult_main
import Theorems.hex_65.hex_16.Thm_GlobalTheory_TensEven_main
import Theorems.hex_fc.hex_f6.Thm_GlobalTheory_TestValuation_main
import Theorems.hex_d4.hex_49.Thm_GlobalTheory_ThFamRead_even
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_1b.hex_3d.Thm_GlobalTheory_ThetaEigen_main
import Theorems.hex_aa.hex_5e.Thm_GlobalTheory_ThetaIrred_main
import Theorems.hex_31.hex_39.Thm_GlobalTheory_ThetaLin_main
import Theorems.hex_2f.hex_9f.Thm_GlobalTheory_ThetaLocalDomain_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_81.hex_e8.Thm_GlobalTheory_TorusLift_main
import Theorems.hex_8e.hex_34.Thm_GlobalTheory_TorusModel_main
import Theorems.hex_05.hex_fd.Thm_GlobalTheory_TorusQuotLift_main
import Theorems.hex_f0.hex_20.Thm_GlobalTheory_TorusQuotientGlue_main
import Theorems.hex_78.hex_5c.Thm_GlobalTheory_TraitChartForm_main
import Theorems.hex_ee.hex_66.Thm_GlobalTheory_TrivFlag_NormsAt_congr
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_d5.hex_6e.Thm_GlobalTheory_TwFam_Gen0_main
import Theorems.hex_0a.hex_73.Thm_GlobalTheory_TwFam_PullRel_main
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
import Theorems.hex_9b.hex_6e.Thm_GlobalTheory_UTautData_main
import Theorems.hex_31.hex_62.Thm_GlobalTheory_UTautData_scaleFn_coe
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_UU_BoxSec_main
import Theorems.hex_57.hex_f1.Thm_GlobalTheory_UU_Eqv_main
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_UU_ExpExt_main
import Theorems.hex_5c.hex_f9.Thm_GlobalTheory_UU_ExpFUniq_main
import Theorems.hex_ca.hex_e3.Thm_GlobalTheory_UU_FESection_main
import Theorems.hex_93.hex_43.Thm_GlobalTheory_UU_IntGen_main
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0b.hex_e5.Thm_GlobalTheory_UU_PointImage_main
import Theorems.hex_76.hex_92.Thm_GlobalTheory_UU_RedAdd_main
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_UU_RedOnto_main
import Theorems.hex_e0.hex_e2.Thm_GlobalTheory_UU_SchurConst_main
import Theorems.hex_87.hex_e1.Thm_GlobalTheory_UU_TorPtEx_main
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_UU_Transl_main
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_UU_Weight_main
import Theorems.hex_4d.hex_16.Thm_GlobalTheory_UnifPreCompare_Carries_congr
import Theorems.hex_4f.hex_35.Thm_GlobalTheory_UnitBallFree_main
import Theorems.hex_6d.hex_3a.Thm_GlobalTheory_UnitBallVal_main
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_ValForm_main
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_ValuedPrincipal_main
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2a.hex_48.Thm_GlobalTheory_WeightTwo_main
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bc.hex_d3.Thm_GlobalTheory_ZH_LabelKernel_main
import Theorems.hex_9b.hex_8c.Thm_GlobalTheory_ZH_PowSec_exists_ne
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_ZH_PsiForm_main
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
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_8c.hex_c8.Thm_PI_HtGenericPt_Pf_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_c5.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_gen
import Theorems.hex_bc.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon GlobalTheory.UCanon.FamFrom
namespace GlobalTheory.UCanon.FamFrom
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D' : Datum H} {l : Geo.Tor.Level H} {c : Coeff l} (L : LowBase D' c) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (iw : L.W →+* R), Function.Injective iw → ∀ (m N : ℕ) (s : Fin m ⊕ Fin N → R) (ε : Fin m ⊕ Fin N → LinearMap.BilinForm ℤ L.D.X), (∀ k, ε k ∈ balForms H.bar L.D.X) → (∀ i, s (.inl i) ∈ maximalIdeal R ∧ s (.inl i) ≠ 0) → (∀ j, IsUnit (s (.inr j))) → (∀ i y, 0 ≤ ε (.inl i) y y) → (∀ y, y ≠ 0 → 0 < ∑ i, ε (.inl i) y y) → Nontrivial L.D.X → ∃ (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t) (e : P.D.toPre.X ≃ₗ[𝓞 E] L.D.X), DivFrom L P.D.toPre P.oD iw s ε e ∧ IsMonomial P.D.toPre (fun i => s (.inl i)) (fun i => (l.M' : ℤ) • pull e.toLinearMap (ε (.inl i))) := by
  intro E _ _ _ H Dl l c L R _ _ _ hB iw hiw m N s ε hε hs hu hpos hdef hnt
  letI := H.starRing
  have hw : H.w0 + star H.w0 = 1 := GlobalTheory.TauTwist.halfUnit_add_star H
  have hM : 0 < l.M' := Nat.lcm_pos (by have := l.three_le; omega) l.A_pos
  letI iD : Module (𝓞 E) (mulDeg L.D l.M').X := L.mod
  obtain ⟨he0, hb0, hU0, oa0, hoa0, hW0⟩ := GlobalTheory.T.degenerationDataNsmulRescale_keeps_laws L.W L.D (𝓞 E) L.oa H.w0 l.M' L.even L.bimult L.w0 L.gen
  have hne : ∃ i, ε (.inl i) ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_ne (0 : L.D.X)
    have h := hdef y hy
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨i, fun h0 => hi (by rw [h0]; rfl)⟩
  obtain ⟨D'', hD, iM, e, hxe, hPE, hTB, hPI, hfin, ⟨oa1, hoa1, hPW⟩, hmono, -, -, -⟩ :=
    GlobalTheory.UTautData.main L.W R (maximalIdeal R) iw hiw (mulDeg L.D l.M') (𝓞 E) oa0 H.w0 hw he0 hb0 hW0 hU0
      (fun i => s (.inl i)) (fun i => (hs i).2) (fun i => (hs i).1) (fun j => (hu j).unit) l.M' hM
      (fun i => ε (.inl i)) (fun j => ε (.inr j)) (fun i => hε _) hpos (fun j => hε _) hdef hne

  set T := GlobalTheory.UTautData.taut D'' e H.w0 (fun i => s (.inl i)) (fun i => (hs i).2) (fun j => (hu j).unit) l.M'
    (fun i => ε (.inl i)) (fun j => ε (.inr j)) with hT
  let D1 : DegData R (maximalIdeal R) := ⟨T, hPE, hTB, hPI, hfin⟩
  obtain ⟨t, P, hPD, hmod, hoD⟩ := GlobalTheory.T.exists_semiAbelian_pelUniformisation_of_norm H R hB D1 (inst := iM) oa1 hPW
  have key : ∀ (Dd : DegData R (maximalIdeal R)) [im : Module (𝓞 E) Dd.toPre.X] (od : Dd.toPre.OAct (𝓞 E)),
      Dd = D1 → HEq im iM → HEq od oa1 → ∃ e' : Dd.toPre.X ≃ₗ[𝓞 E] L.D.X,
        DivFrom L Dd.toPre od iw s ε e' ∧
        IsMonomial Dd.toPre (fun i => s (.inl i)) (fun i => (l.M' : ℤ) • pull e'.toLinearMap (ε (.inl i))) := by
    rintro Dd im od rfl h1 h2
    have h1' := eq_of_heq h1
    subst im
    have h2' := eq_of_heq h2
    subst od
    letI : Module (𝓞 E) D1.toPre.X := iM
    let e₁ : D1.toPre.X ≃ₗ[𝓞 E] L.D.X := e
    refine ⟨e₁, ?_, hmono⟩
    obtain ⟨h2p, hx2, he2⟩ := isPullDeg_rescale_inv iw (mulDeg L.D l.M') D''
      (GlobalTheory.UTautData.scaleFn (GlobalTheory.UTautData.coordsK (fun i => s (.inl i)) (fun i => (hs i).2) (fun j => (hu j).unit))
        H.w0 (GlobalTheory.UTautData.forms l.M' (fun i => pull e.toLinearMap (ε (.inl i)))
          (fun j => pull e.toLinearMap (ε (.inr j))))) hD
    refine ⟨_, h2p, fun y => ?_, fun y => (hx2 y).trans (hxe y).symm, fun x => ?_⟩
    · rw [inv_inv]
      refine (GlobalTheory.UTautData.scaleFn_coe _ _ _ _ _ _ _ _).trans ?_
      rw [Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h3 : e₁ (H.w0 • y) = H.w0 • e₁ y := e₁.map_smul H.w0 y
        show _ = algebraMap R (FractionRing R) (s (.inl i)) ^ ((l.M' : ℤ) * ε (.inl i) (e₁ y) (H.w0 • e₁ y))
        rw [← h3]
        rfl
      · refine Finset.prod_congr rfl fun j _ => ?_
        have h3 : e₁ (H.w0 • y) = H.w0 • e₁ y := e₁.map_smul H.w0 y
        show _ = algebraMap R (FractionRing R) (s (.inr j)) ^ ((l.M' : ℤ) * ε (.inr j) (e₁ y) (H.w0 • e₁ y))
        rw [← h3, (hu j).unit_spec]
        rfl
    · rw [he2]
      have h := hoa1 x
      rw [hoa0] at h
      exact h
  obtain ⟨e', h1, h2⟩ := key P.D P.oD hPD hmod hoD
  exact ⟨t, P, e', h1, h2⟩
end GlobalTheory.UCanon.FamFrom
