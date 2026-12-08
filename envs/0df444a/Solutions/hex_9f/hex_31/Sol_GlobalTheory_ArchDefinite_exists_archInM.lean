-- Prove2me | solution 1 for GlobalTheory.ArchDefinite.exists_archInM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T05:41:03.801756+00:00
-- url     : https://prove2.me/submissions/9f4c7866-e03a-41a3-aa89-6f252666e067

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_e1.hex_f3.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneCusp
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_e1.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradStatementPfB
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_TranscendenceDegreeRatiosCuspFormsComponents
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_a0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CurvatureMarginsDefiniteCaseStatement
import Definitions.hex_1a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_RunWeightDominantAndGapsDefiniteCaseStatement
import Definitions.hex_2e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCuspFormNonzeroEveryComponentStatement
import Definitions.hex_7d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ThetaArchimedeanDataDefiniteModelsNonempty
import Theorems.hex_84.hex_f1.Thm_GlobalTheory_ArchDefinite_exists_pos_le_firstMinimum_definiteForm
import Theorems.hex_7a.hex_ef.Thm_GlobalTheory_ArchDefinite_exists_le_sum_sq
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_44.hex_bd.Thm_Formalism_L2_Pj_sec_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_af.hex_85.Thm_Formalism_MainNotions_Gaps_T0_SumDat_rr_nonneg
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_30.hex_60.Thm_GlobalTheory_BigTrdeg_isSec_one
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_1f.hex_96.Thm_GlobalTheory_FrameThetaCompare_base_psi_levi_lower_bound
import Theorems.hex_01.hex_9a.Thm_GlobalTheory_FrameThetaCompare_base_psi_weighted_cf
import Theorems.hex_a2.hex_5b.Thm_GlobalTheory_FrameThetaCompare_frame_theta_const_pos
import Theorems.hex_0e.hex_d0.Thm_GlobalTheory_FrameThetaCompare_frame_theta_weight_pos
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_FrameThetaCompare_pnorm_nonneg
import Theorems.hex_d7.hex_20.Thm_GlobalTheory_FrameThetaCompare_posF
import Theorems.hex_15.hex_cf.Thm_GlobalTheory_FrameThetaCompare_posL
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_FrameThetaCompare_transfer
import Theorems.hex_05.hex_5b.Thm_GlobalTheory_FrameThetaCompare_w_nz
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_TransferAt_transfer
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_31.hex_92.Thm_GlobalTheory_PoincareSeriesCompare_not_isIso_of_definite
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_07.hex_d6.Thm_GlobalTheory_ProperImmersionPoint_pnorm_sq
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_e2.hex_6a.Thm_GlobalTheory_T_curvature_margins_definite_case
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_6f.hex_d8.Thm_GlobalTheory_TorusCoord_c_pos
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_0b.hex_bf.Thm_PI_FdFjNearSup_W_pnorm_nonneg
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_5b.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_nonneg
import Theorems.hex_10.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_pnorm_sq
import Theorems.hex_d1.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_RgC_leviV_const
import Theorems.hex_4a.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_phla_nsmul
import Theorems.hex_55.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivD_pnorm_sq
import Theorems.hex_72.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_pnorm_nonneg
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
import Theorems.hex_0d.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicThreshold_c_pos
import Theorems.hex_9d.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantFamilyNorms_c_pos
import Theorems.hex_3b.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_sec_mul
import Theorems.hex_1b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_c_pos
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_71.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_thp_ne
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.pairingMatrix_apply
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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


section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
noncomputable section
namespace GlobalTheory.ArchDefinite
section Model
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
private theorem antitone_of_succ_le_torus_haar_measure {r : ℕ} (f : Fin r → ℤ) (hf : ∀ a b : Fin r, (b : ℕ) = a + 1 → f b ≤ f a) :
    ∀ a b : Fin r, a ≤ b → f b ≤ f a := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  simp only [Fin.mk_le_mk] at hab
  revert hb
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ n hn ih =>
    intro hb
    exact (hf ⟨n, by omega⟩ ⟨n + 1, hb⟩ rfl).trans (ih (by omega))
private theorem exists_injective_leviM_eq_sum_weight_sq (X : Data E r) (hp : X.p0 = 0) (x0 : Frame X.Ψ r) (z : ReciprocityTheory.L2DbarEstimates.V (nd X))
    (hz : cpt X x0 z ∈ X.dom) :
    ∃ D : (Fin (nd X) → ℂ) →ₗ[ℂ] (Fin (nd X) → ℂ), Function.Injective D ∧ ∀ (la : Wt X.Ψ r) ξ,
      leviM X (phla X la) x0 z ξ = ∑ e : Ent X,
        ((la e.1 e.2.1.2 : ℝ) - (la e.1 e.2.1.1 : ℝ)) * ‖D ξ (Fintype.equivFin (Ent X) e)‖ ^ 2 := by
  obtain ⟨x1, D, -, hD, -, hdiag, -⟩ := GlobalTheory.FrameThetaCompare.transfer X x0 z hz
  refine ⟨D, hD, fun la ξ => ?_⟩
  have h := hdiag la ξ
  change GlobalTheory.IndefiniteRowSideFullHecke.CurvatureFamilyNorm.curv X x0 la z ξ = _
  rw [h, GlobalTheory.FrameThetaCompare.diagForm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [sgn, hp]
private theorem leviM_pos_of_isStrictDom (X : Data E r) (hp : X.p0 = 0) (la : Wt X.Ψ r) (hla : IsStrictDom X la)
    (x0 : Frame X.Ψ r) (hx0 : x0 ∈ X.dom) (z : ReciprocityTheory.L2DbarEstimates.V (nd X)) (hz : cpt X x0 z ∈ X.dom) (ξ : Fin (nd X) → ℂ)
    (hξ : ξ ≠ 0) : 0 < leviM X (phla X la) x0 z ξ := by
  obtain ⟨D, hD, hl⟩ := exists_injective_leviM_eq_sum_weight_sq X hp x0 z hz
  rw [hl]
  have hDξ : D ξ ≠ 0 := fun h => hξ (hD (h.trans (map_zero D).symm))
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hDξ
  have hm' : D ξ m ≠ 0 := by simpa using hm
  set m2 : Fin (Fintype.card (Ent X)) := m with hm2
  have hterm : ∀ e : Ent X, 0 ≤ ((la e.1 e.2.1.2 : ℝ) - (la e.1 e.2.1.1 : ℝ)) *
      ‖D ξ (Fintype.equivFin (Ent X) e)‖ ^ 2 := by
    intro e
    have hlt := (hla e.1).2.1 e.2.1.2 e.2.1.1 (by omega) e.2.2
    have : (la e.1 e.2.1.1 : ℝ) < la e.1 e.2.1.2 := by exact_mod_cast hlt
    positivity
  set e0 := (Fintype.equivFin (Ent X)).symm m2 with he0
  refine Finset.sum_pos' (fun e _ => hterm e) ⟨e0, Finset.mem_univ _, ?_⟩
  have hlt := (hla e0.1).2.1 e0.2.1.2 e0.2.1.1 (by omega) e0.2.2
  have h1 : (0 : ℝ) < (la e0.1 e0.2.1.2 : ℝ) - (la e0.1 e0.2.1.1 : ℝ) := by
    have : (la e0.1 e0.2.1.1 : ℝ) < la e0.1 e0.2.1.2 := by exact_mod_cast hlt
    linarith
  have h2 : (0 : ℝ) < ‖D ξ (Fintype.equivFin (Ent X) e0)‖ ^ 2 := by
    rw [he0, Equiv.apply_symm_apply]
    exact pow_pos (norm_pos_iff.mpr hm') 2
  exact mul_pos h1 h2
end Model
end GlobalTheory.ArchDefinite
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
noncomputable section
open GlobalTheory GlobalTheory.ArchDefinite
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ArchDefinite
theorem _root_.solution (X : Data E r) (hr : 0 < r) (hp : X.p0 = 0) (hΨ : Nonempty X.Ψ) (L F : Wt X.Ψ r) (T N : ℕ)
    (hn : 2 ≤ nd X) (hT : 11 * nd X ^ 2 ≤ T) (hL : IsStrictDom X L)
    (hgap : ∀ (τ : X.Ψ) (a b : Fin r), (b : ℕ) = a + 1 →
      (F - kapW X - nd X • L) τ b + 2 * (L τ a - L τ b) ≤ (F - kapW X - nd X • L) τ a)
    (w : Fin N → Frame X.Ψ r → ℂ) (hw : ∀ k, w k ∈ X.SSgt L 0) (hw0 : ∀ x ∈ X.dom, ∃ k, w k x ≠ 0)
    (th2 : Frame X.Ψ r → ℂ) (h2 : th2 ∈ X.SSgt ((nd X + 4) • L - F) 0) (h20 : ∃ x ∈ X.dom, th2 x ≠ 0)
    (thp : Frame X.Ψ r → ℂ) (h3 : thp ∈ X.SSgt F 0) (h30 : ∃ x ∈ X.dom, thp x ≠ 0) :
    ∃ (Xa : ArchInM X) (hN : Xa.N = N) (k0 : Fin N), Xa.L = L ∧ Xa.Fp = F ∧ Xa.T = T ∧ Xa.c1 = 1 ∧
      (∀ a, Xa.w a = w (Fin.cast hN a)) ∧ Xa.i * (Xa.g0 / 2) = 1 ∧ (∀ x, Xa.et x * Xa.th1 x = w k0 x ^ 2) ∧
      GlobalTheory.Shares.Margins X Xa := by
  classical
  have hniso : ∀ ξ, ¬ X.IsIso ξ := GlobalTheory.PoincareSeriesCompare.not_isIso_of_definite X (Or.inl hp)
  have hsec : ∀ k, X.IsSec L (w k) := fun k => (hw k).1.1.1

  have hA2 : ∀ τ (a b : Fin r), a ≤ b →
      (F - kapW X - nd X • L) τ b - 2 * L τ b ≤ (F - kapW X - nd X • L) τ a - 2 * L τ a := fun τ =>
    antitone_of_succ_le_torus_haar_measure (fun i => (F - kapW X - nd X • L) τ i - 2 * L τ i) fun a b hab => by
      have := hgap τ a b hab; linarith
  have hLa : ∀ τ (a b : Fin r), a ≤ b → L τ b ≤ L τ a := by
    intro τ a b hab
    rcases hab.lt_or_eq with h | h
    · exact ((hL τ).2.1 a b (by omega) h).le
    · rw [h]
  have hA : ∀ τ (a b : Fin r), a ≤ b → (F - kapW X - nd X • L) τ b ≤ (F - kapW X - nd X • L) τ a := by
    intro τ a b hab
    have h1 := hA2 τ a b hab
    have h2 := hLa τ a b hab
    linarith
  obtain ⟨x1, hx1, hth2⟩ := h20
  obtain ⟨k0, hk0⟩ := hw0 x1 hx1
  obtain ⟨ε, hε, hle⟩ := exists_pos_le_firstMinimum_definiteForm X hr hp
  obtain ⟨cw, hcw, hcwle⟩ := exists_le_sum_sq X hp L w hsec hw0
  have hTpos : (0 : ℝ) < T := by
    have : 44 ≤ T := by nlinarith
    exact_mod_cast (show 0 < T by omega)

  have hsq : (fun x => w k0 x ^ 2) ∈ X.SSgt (2 • L - 0) 0 := by
    have hs : X.IsSec (2 • L - 0) (fun x => w k0 x ^ 2) := by
      have := ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership.sec_mul X (hsec k0) (hsec k0)
      have e1 : (2 • L - 0 : Wt X.Ψ r) = L + L := by rw [sub_zero, two_nsmul]
      have e2 : (fun x => w k0 x ^ 2) = w k0 * w k0 := by funext x; simp [sq]
      rw [e1, e2]; exact this
    obtain ⟨C0, hC0⟩ := (hw k0).1.1.2
    have hpn : ∀ x ∈ X.dom, X.pnorm (2 • L - 0) (fun x => w k0 x ^ 2) x = X.pnorm L (w k0) x ^ 2 := by
      intro x hx
      have h1 := ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD.pnorm_sq X hx (2 • L - 0) (fun x => w k0 x ^ 2)
      have h2 := ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD.pnorm_sq X hx L (w k0)
      have h3 : phla X (2 • L - 0) x = 2 * phla X L x := by
        rw [sub_zero, ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivD.phla_nsmul X hx 2 L]; norm_num
      rw [← pow_left_inj₀ (GlobalTheory.FrameThetaCompare.pnorm_nonneg X _ _ x)
        (pow_nonneg (GlobalTheory.FrameThetaCompare.pnorm_nonneg X _ _ x) 2) two_ne_zero, h1, ← pow_mul,
        show 2 * 2 = 2 * 2 from rfl, pow_mul, h2, h3, norm_pow]
      rw [show -(2 * phla X L x) = -phla X L x + -phla X L x by ring, Real.exp_add]
      ring
    have hbdd : X.IsBddSec (2 • L - 0) (fun x => w k0 x ^ 2) := by
      refine ⟨hs, C0 ^ 2, fun x hx => ?_⟩
      rw [hpn x hx]
      exact pow_le_pow_left₀ (GlobalTheory.FrameThetaCompare.pnorm_nonneg X _ _ x) (hC0 x hx) 2
    exact ⟨⟨hbdd, fun ξ hξ => absurd hξ (hniso ξ)⟩, fun ξ hξ => absurd hξ (hniso ξ)⟩
  have hSD2 : IsStrictDom X (2 • L - 0) := by
    intro τ
    refine ⟨fun i j hij hj => ?_, fun i j hi hij => ?_, fun i j hi hj => ?_⟩
    · exact absurd hj (by omega)
    · have := (hL τ).2.1 i j hi hij
      have e : ∀ k, (2 • L - 0 : Wt X.Ψ r) τ k = 2 * L τ k := fun k => by simp [two_mul]
      rw [e, e]
      linarith
    · exact absurd hi (by omega)
  let Xa : ArchInM X :=
    { L := L, de := 0, Fp := F, T := T, i := 1, g0 := 2, N := N, c := 1 / (2 * T), c1 := 1, a1 := 1, rr := 0
      n_ge := hn
      T_ge := hT
      i_pos := le_rfl
      genus_pos := by norm_num
      c_pos := by positivity
      frame_theta_const_pos := one_pos
      frame_theta_weight_pos := one_pos
      rr_nonneg := le_rfl
      Tcg0 := by
        rw [le_iff_eq_or_lt]; left
        field_simp
        try norm_num
      rr_le := by simp
      w := w
      w_van := hw
      w_nz := hw0
      ph := fun _ => 0
      ph_inv := fun _ _ _ _ _ _ => rfl
      ph_nonneg := fun _ _ => le_rfl
      p1 := ⟨1, ε, one_pos, hε, fun x hx hlt => absurd (hle x hx) (not_le.mpr hlt)⟩
      p2 := fun x _ => by simp; positivity
      p3 := ⟨1 / cw, fun x hx => by
        have h1 : (1 : ℝ) ≤ 1 / cw * ∑ k, X.pnorm L (w k) x ^ 2 := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hcw, one_mul]
          exact hcwle x hx
        simpa using h1⟩
      et := fun _ => 1
      genus_even := even_two
      et_sec := by simpa using GlobalTheory.BigTrdeg.isSec_one X
      et_ne := ⟨x1, hx1, one_ne_zero⟩
      p4 := ⟨1, fun x _ => by simp [Data.pnorm]⟩
      th1 := fun x => w k0 x ^ 2
      firstTheta_vanishes := hsq
      firstTheta_ne_zero := ⟨x1, hx1, pow_ne_zero 2 hk0⟩
      th2 := th2
      secondTheta_vanishes := h2
      secondTheta_ne_zero := ⟨x1, hx1, hth2⟩
      thp := thp
      thp_van := h3
      thp_ne := h30
      ps0 := fun _ => 0
      potential_invariant := fun _ _ _ _ _ _ => rfl
      potential_smooth := fun _ _ => contDiffOn_const
      base_psi_levi_lower_bound := fun x0 _ z _ ξ => by
        have h0 := ReciprocityTheory.ChartRestriction.G.AR.Up.RgC.leviV_const (n := nd X) (0 : ℝ) z ξ
        rw [Complex.ofReal_zero] at h0
        simp [leviM, h0]
      base_psi_weighted_cf := ⟨⟨0, 0, fun x _ => by simp⟩, fun η _ _ =>
        ⟨0, 0, fun x _ ξ hξ _ => absurd hξ (hniso ξ)⟩⟩
      posL := fun x0 hx0 z hz ξ hξ => leviM_pos_of_isStrictDom X hp L hL x0 hx0 z hz ξ hξ
      posLde := fun x0 hx0 z hz ξ hξ => leviM_pos_of_isStrictDom X hp _ hSD2 x0 hx0 z hz ξ hξ
      posF := ⟨1, one_pos, fun t _ _ x0 _ z hz ξ => by
        obtain ⟨D, -, hl⟩ := exists_injective_leviM_eq_sum_weight_sq X hp x0 z hz
        simp only [mul_zero, zero_div, zero_mul, sub_zero, mul_one]
        rw [hl, hl, Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        have h := hA2 e.1 e.2.1.2 e.2.1.1 e.2.2.le
        have h' : (2 : ℝ) * ((L e.1 e.2.1.2 : ℝ) - (L e.1 e.2.1.1 : ℝ)) ≤
            ((F - kapW X - nd X • L) e.1 e.2.1.2 : ℝ) - ((F - kapW X - nd X • L) e.1 e.2.1.1 : ℝ) := by
          have : ((2 * (L e.1 e.2.1.2 - L e.1 e.2.1.1) : ℤ) : ℝ) ≤
              (((F - kapW X - nd X • L) e.1 e.2.1.2 - (F - kapW X - nd X • L) e.1 e.2.1.1 : ℤ) : ℝ) := by
            exact_mod_cast (by linarith)
          push_cast at this; linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (by positivity)⟩ }
  refine ⟨Xa, rfl, k0, rfl, rfl, rfl, rfl, fun a => rfl, by norm_num [Xa], fun x => one_mul _, ?_⟩
  exact GlobalTheory.T.curvature_margins_definite_case E r X Xa hp hΨ (fun _ => rfl) hL hA
end GlobalTheory.ArchDefinite
