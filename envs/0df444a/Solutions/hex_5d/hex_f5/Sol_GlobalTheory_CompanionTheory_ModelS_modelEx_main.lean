-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.modelEx_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:34:37.354649+00:00
-- url     : https://prove2.me/submissions/f4542281-3568-4ed4-877b-60fcd8b08759

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_0f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeRealLieHomStatement
import Definitions.hex_eb.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativePreservesEquivariantStatement
import Definitions.hex_d2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeLowerBlockAtOneStatement
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionSmoothStatement
import Definitions.hex_aa.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOneStatement
import Definitions.hex_fc.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionParabolicEquivariantStatement
import Definitions.hex_7e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionDerivativeAtOneStatement
import Definitions.hex_09.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeightStatement
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKFiniteStatement
import Definitions.hex_e9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaParabolicUnitaryStatement
import Definitions.hex_16.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnitaryGroupStatement
import Definitions.hex_83.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightDerivativeEqZeroStatement
import Definitions.hex_0f.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KActionSkewAdjointL2Statement
import Definitions.hex_36.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerProductHermitianFormStatement
import Definitions.hex_46.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOnUnitaryOfVanishAtOneStatement
import Definitions.hex_50.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsKFiniteSubmoduleContainingStatement
import Definitions.hex_4c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterActsByScalarOnCyclicStatement
import Definitions.hex_4a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantEvalLowestStatement
import Definitions.hex_f6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteGeneratorStatement
import Definitions.hex_11.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInvariantCommuteOfCommuteStatement
import Definitions.hex_4f.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValuePermInvariantStatement
import Definitions.hex_17.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermShiftedWeightEqInfCharStatement
import Definitions.hex_cd.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightMemConeStatement
import Definitions.hex_fc.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealModelExists
import Theorems.hex_34.hex_ae.Thm_GlobalTheory_CompanionTheory_ModelS_muZ_cast
import Theorems.hex_2f.hex_c7.Thm_GlobalTheory_CompanionTheory_ModelS_model_of_ops
import Theorems.hex_71.hex_b7.Thm_GlobalTheory_CompanionTheory_ModelS_res_gl
import Theorems.hex_23.hex_47.Thm_GlobalTheory_CompanionTheory_ModelS_first_raising_mem_equivariant
import Theorems.hex_9f.hex_0f.Thm_GlobalTheory_CompanionTheory_ModelS_first_lowering_mem_equivariant
import Theorems.hex_02.hex_e3.Thm_GlobalTheory_CompanionTheory_ModelS_evaluation_raising_lowering
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_e2.hex_60.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_add
import Theorems.hex_e6.hex_45.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_e0.hex_c6.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_add
import Theorems.hex_82.hex_76.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_add
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_cc.hex_a0.Thm_GlobalTheory_CompactDS_HasModel_add
import Theorems.hex_70.hex_89.Thm_GlobalTheory_CompanionTheory_GLK_Pair_gl_pair
import Theorems.hex_84.hex_4a.Thm_GlobalTheory_CompanionTheory_ModelS_unit_mem
import Theorems.hex_32.hex_ed.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_toG_val
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_CompanionTheory_RCalc_mulL_apply
import Theorems.hex_5f.hex_2a.Thm_GlobalTheory_CompanionTheory_RCalc_mulR_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_d5.hex_ec.Thm_GlobalTheory_SuVPar_one_mem
import Theorems.hex_ec.hex_7f.Thm_GlobalTheory_T_eq_zero_on_unitary_of_vanish_at_one
import Theorems.hex_14.hex_41.Thm_GlobalTheory_T_exists_haar_unitary_group
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_T_inducedFunction_at_one
import Theorems.hex_bb.hex_7b.Thm_GlobalTheory_T_inducedFunction_derivative_at_one
import Theorems.hex_63.hex_87.Thm_GlobalTheory_T_inducedFunction_k_finite
import Theorems.hex_7c.hex_70.Thm_GlobalTheory_T_inducedFunction_k_highest_weight
import Theorems.hex_66.hex_28.Thm_GlobalTheory_T_inducedFunction_parabolic_equivariant
import Theorems.hex_0b.hex_ad.Thm_GlobalTheory_T_inducedFunction_smooth
import Theorems.hex_58.hex_52.Thm_GlobalTheory_T_integral_right_derivative_eq_zero
import Theorems.hex_2d.hex_f6.Thm_GlobalTheory_T_iwasawa_parabolic_unitary
import Theorems.hex_ac.hex_1d.Thm_GlobalTheory_T_k_action_skew_adjoint_l2
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_T_l2_inner_product_hermitian_form
import Theorems.hex_84.hex_3d.Thm_GlobalTheory_T_right_derivative_real_lie_hom
import Theorems.hex_0f.hex_df.Thm_GlobalTheory_UnitaryContainsType_restr_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.ByParts.toG_val
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulL_apply
attribute [local simp] GlobalTheory.CompanionTheory.RCalc.mulR_apply
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.DefU.AU.hasWt_mk
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryContainsType.restr_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ModelS
theorem _root_.solution : ModelEx := by
  intro n lam hlam lev hlev
  classical
  letI : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := borel _
  haveI : BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := ⟨rfl⟩
  obtain ⟨κ, hκ1, hκ2, hκ3⟩ := GlobalTheory.T.exists_haar_unitary_group n
  have hmem := GlobalTheory.T.inducedFunction_smooth n lam hlam lev hlev
  let F : SmF n := ⟨fRaw lam lev, hmem⟩
  have hF : F.1 = fRaw lam lev := rfl
  have hFe : F ∈ Eqv lev F.1 := fun p hp g hg => GlobalTheory.T.inducedFunction_parabolic_equivariant n lam hlam lev hlev p hp g hg
  have hF1 : F.1 1 = 1 := GlobalTheory.T.inducedFunction_at_one n lam lev
  let A := Algebra.adjoin ℂ {T : Module.End ℂ (SmF n) | ∃ a b, T = e1 DR a b ∨ T = e2 DR a b}
  have hcyc : ∀ w, w ∈ cyc F ↔ ∃ T ∈ A, T F = w := by
    intro w
    simp [cyc, A, Submodule.mem_map]
  have hEq : ∀ T ∈ A, ∀ h ∈ Eqv lev F.1, T h ∈ Eqv lev F.1 := by
    intro T hT
    induction hT using Algebra.adjoin_induction with
    | mem T hT =>
      obtain ⟨a, b, rfl | rfl⟩ := hT
      · exact fun h hh => first_raising_mem_equivariant lev _ a b hh
      · intro h hh
        simp only [e2, LinearMap.neg_apply]
        exact Submodule.neg_mem _ (first_lowering_mem_equivariant lev _ b a hh)
    | algebraMap r => intro w hw; simpa [Module.algebraMap_end_apply] using Submodule.smul_mem _ r hw
    | add T T' _ _ h h' => intro w hw; exact Submodule.add_mem _ (h w hw) (h' w hw)
    | mul T T' _ _ h h' => intro w hw; exact h _ (h' w hw)
  have hWE : ∀ w ∈ cyc F, w ∈ Eqv lev F.1 := by
    intro w hw
    obtain ⟨T, hT, rfl⟩ := (hcyc w).1 hw
    exact hEq T hT F hFe
  have st1 : ∀ a b, ∀ w ∈ cyc F, e1 DR a b w ∈ cyc F := by
    intro a b w hw
    obtain ⟨T, hT, rfl⟩ := (hcyc w).1 hw
    exact (hcyc _).2 ⟨e1 DR a b * T, A.mul_mem (Algebra.subset_adjoin ⟨a, b, Or.inl rfl⟩) hT, rfl⟩
  have st2 : ∀ a b, ∀ w ∈ cyc F, e2 DR a b w ∈ cyc F := by
    intro a b w hw
    obtain ⟨T, hT, rfl⟩ := (hcyc w).1 hw
    exact (hcyc _).2 ⟨e2 DR a b * T, A.mul_mem (Algebra.subset_adjoin ⟨a, b, Or.inr rfl⟩) hT, rfl⟩
  obtain ⟨hsym, hnn, hadd, hsm, hdef⟩ := GlobalTheory.T.l2_inner_product_hermitian_form n κ
  have hzero : ∀ w ∈ cyc F, (∀ k : Matrix.unitaryGroup (Fin n) ℂ, w.1 k.1 = 0) → w = 0 := by
    intro w hw hk
    apply Subtype.ext
    funext g
    by_cases hg : g ∈ GLs n
    · obtain ⟨p, hp, k, rfl⟩ := GlobalTheory.T.iwasawa_parabolic_unitary n lev hlev.1 g hg
      have := hWE w hw p hp k.1 (GlobalTheory.CompanionTheory.ModelS.unit_mem k)
      simp [this, hk k]
    · exact w.2.2 g hg
  let core : InnerProductSpace.Core ℂ (cyc F) :=
    { inner := fun x y => ipK κ x.1 y.1
      conj_inner_symm := fun x y => hsym x.1 y.1
      re_inner_nonneg := fun x => hnn x.1
      add_left := fun x y z => hadd x.1 y.1 z.1
      smul_left := fun x y c => hsm c x.1 y.1
      definite := fun x hx => Subtype.ext (hzero x.1 x.2 (hdef x.1 hx)) }
  letI : NormedAddCommGroup (cyc F) := @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ core
  letI : InnerProductSpace ℂ (cyc F) := InnerProductSpace.ofCore core.toCore
  obtain ⟨g1, g2, cm⟩ := GlobalTheory.CompanionTheory.GLK.Pair.gl_pair n (SmF n) DR (GlobalTheory.T.right_derivative_real_lie_hom n).1 (GlobalTheory.T.right_derivative_real_lie_hom n).2.1 (GlobalTheory.T.right_derivative_real_lie_hom n).2.2
  let F1 : Fin n → Fin n → Module.End ℂ (cyc F) := fun a b => (e1 DR a b).restrict (st1 a b)
  let F2 : Fin n → Fin n → Module.End ℂ (cyc F) := fun a b => (e2 DR a b).restrict (st2 a b)
  have hKc : ∀ a b (x : cyc F), ((kF F1 F2 a b x : cyc F) : SmF n) = Kf a b x.1 := fun _ _ _ => rfl
  let f : cyc F := ⟨F, (hcyc F).2 ⟨1, A.one_mem, rfl⟩⟩
  let ev : cyc F →ₗ[ℂ] ℂ := ev1.comp (cyc F).subtype
  obtain ⟨S₁, fd₁, hf₁, st₁⟩ := GlobalTheory.T.inducedFunction_k_finite n lam hlam lev hlev F hF
  obtain ⟨hh1, hh2⟩ := GlobalTheory.T.inducedFunction_k_highest_weight n lam hlam lev hlev F hF
  have hder := GlobalTheory.T.inducedFunction_derivative_at_one n lam hlam lev hlev F hF
  refine model_of_ops lam lev hlev F1 F2 f ev (res_gl _ _ st1 g1) (res_gl _ _ st2 g2) ?_ ?_ ?_
    (S₁.comap (cyc F).subtype) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b c d
    refine LinearMap.ext fun w => Subtype.ext ?_
    exact congrArg (fun T => T w.1) (cm a b c d)
  · intro a b x y
    exact GlobalTheory.T.k_action_skew_adjoint_l2 n κ (GlobalTheory.T.integral_right_derivative_eq_zero n κ) a b x.1 y.1
  · intro x
    have key : ∀ T ∈ A, ∃ T' ∈ alg F1 F2, ∀ w : cyc F, ((T' w : cyc F) : SmF n) = T w.1 := by
      intro T hT
      induction hT using Algebra.adjoin_induction with
      | mem T hT =>
        obtain ⟨a, b, rfl | rfl⟩ := hT
        · exact ⟨F1 a b, Algebra.subset_adjoin ⟨a, b, Or.inl rfl⟩, fun _ => rfl⟩
        · exact ⟨F2 a b, Algebra.subset_adjoin ⟨a, b, Or.inr rfl⟩, fun _ => rfl⟩
      | algebraMap r =>
        exact ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ r, fun w => by simp [Module.algebraMap_end_apply]⟩
      | add T T' _ _ h h' =>
        obtain ⟨P, hP, hP'⟩ := h
        obtain ⟨Q, hQ, hQ'⟩ := h'
        exact ⟨P + Q, Subalgebra.add_mem _ hP hQ, fun w => by simp [hP', hQ']⟩
      | mul T T' _ _ h h' =>
        obtain ⟨P, hP, hP'⟩ := h
        obtain ⟨Q, hQ, hQ'⟩ := h'
        exact ⟨P * Q, Subalgebra.mul_mem _ hP hQ, fun w => by simp [hP', hQ']⟩
    obtain ⟨T, hT, hTx⟩ := (hcyc x.1).1 x.2
    obtain ⟨T', hT', hc⟩ := key T hT
    exact ⟨T', hT', Subtype.ext (by rw [hc f]; exact hTx)⟩
  · let φ : ↥(S₁.comap (cyc F).subtype) →ₗ[ℂ] S₁ :=
      ((cyc F).subtype ∘ₗ (S₁.comap (cyc F).subtype).subtype).codRestrict S₁ (fun x => x.2)
    exact Module.Finite.of_injective φ (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun t : ↥S₁ => (t : SmF n)) h)))
  · exact hf₁
  · intro a b w hw
    exact st₁ a b w.1 hw
  · refine ⟨fun a => ?_, fun a b hab _ => ?_⟩
    · apply Subtype.ext
      rw [hKc]
      have := hh2 a
      rw [← muZ_cast]
      simpa [f] using this
    · apply Subtype.ext
      rw [hKc]
      exact hh1 a b hab
  · show F.1 1 ≠ 0
    rw [hF1]
    exact one_ne_zero
  · intro a b v hl hne
    have := (evaluation_raising_lowering lev F v.1 hFe hF1 (hWE _ v.2) a b hl).1
    have h0 := (hder a b hl).1
    show (e1 DR a b v.1).1 1 = 0
    rw [this, h0, if_neg hne, zero_mul]
  · intro a v
    have := (evaluation_raising_lowering lev F v.1 hFe hF1 (hWE _ v.2) a a le_rfl).1
    have h0 := (hder a a le_rfl).1
    show (e1 DR a a v.1).1 1 = _ * v.1.1 1
    rw [this, h0, if_pos rfl]
  · intro a b v hl hne
    have := (evaluation_raising_lowering lev F v.1 hFe hF1 (hWE _ v.2) a b hl).2
    have h0 := (hder a b hl).2
    show (-(e2 DR b a v.1)).1 1 = 0
    simp only [e2, neg_neg, LinearMap.neg_apply]
    rw [this, h0, if_neg hne, zero_mul]
  · intro a v
    have := (evaluation_raising_lowering lev F v.1 hFe hF1 (hWE _ v.2) a a le_rfl).2
    have h0 := (hder a a le_rfl).2
    show (-(e2 DR a a v.1)).1 1 = _ * v.1.1 1
    simp only [e2, neg_neg, LinearMap.neg_apply]
    rw [this, h0, if_pos rfl]
  · intro S fdS stS ev0 w hw
    haveI := fdS
    have hS := GlobalTheory.T.eq_zero_on_unitary_of_vanish_at_one n (S.map (cyc F).subtype) inferInstance (by
        intro a b u hu
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hu
        exact Submodule.mem_map.2 ⟨kF F1 F2 a b v, stS a b v hv, rfl⟩) (by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hu
        exact ev0 v hv) w.1 (Submodule.mem_map.2 ⟨w, hw, rfl⟩)
    exact Subtype.ext (hzero w.1 w.2 hS)
end GlobalTheory.CompanionTheory.ModelS
