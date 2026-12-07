-- Prove2me | solution 2 for GlobalTheory.PeakWeight.peak_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:42:57.041463+00:00
-- url     : https://prove2.me/submissions/4430bf19-d0e5-4b9c-a645-92f77071f8a3

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_b7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallWeightPotentialDensityBoundsStatement
import Definitions.hex_6d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNearStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentityStatement
import Definitions.hex_a6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormsTransportToOrthonormalChartOriginStatement
import Definitions.hex_d7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMarginOrthonormalChartOriginStatement
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormCutoffLogWeightLowerBoundStatement
import Definitions.hex_31.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarDerivCutoffNormSqBoundAnnulusStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBallExtendByZeroInvariantStatement
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNotMemChartBallSaturationStatement
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantExtensionMeasurableContDiffOnChartStatement
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHormanderPeakCutoffSingularWeights
import Theorems.hex_15.hex_0a.Thm_GlobalTheory_PeakWeight_weight_smooth
import Theorems.hex_26.hex_4c.Thm_GlobalTheory_PeakWeight_weight_levi
import Theorems.hex_a1.hex_e2.Thm_GlobalTheory_PeakWeight_nd_le
import Theorems.hex_e5.hex_bf.Thm_GlobalTheory_PeakWeight_one_le_card
import Theorems.hex_1f.hex_5d.Thm_GlobalTheory_PeakWeight_levi_lower
import Theorems.hex_12.hex_56.Thm_GlobalTheory_PeakWeight_annulus_integral
import Theorems.hex_f3.hex_26.Thm_GlobalTheory_PeakWeight_pole
import Theorems.hex_bc.hex_3a.Thm_GlobalTheory_PeakWeight_muF_ball_lt_top
import Theorems.hex_c9.hex_76.Thm_GlobalTheory_PeakWeight_exists_cutoff
import Theorems.hex_16.hex_75.Thm_GlobalTheory_PeakWeight_margin_num
import Theorems.hex_49.hex_0c.Thm_GlobalTheory_PeakWeight_quarter
import Theorems.hex_76.hex_80.Thm_GlobalTheory_PeakWeight_contDiff_cut
import Theorems.hex_5c.hex_9c.Thm_GlobalTheory_PeakWeight_contDiff_eta
import Theorems.hex_c5.hex_dd.Thm_GlobalTheory_PeakWeight_delta_le
import Theorems.hex_f0.hex_20.Thm_GlobalTheory_PeakWeight_eta_zero
import Theorems.hex_08.hex_88.Thm_GlobalTheory_PeakWeight_eta_nonpos
import Theorems.hex_1c.hex_62.Thm_GlobalTheory_PeakWeight_eta_succ_le
import Theorems.hex_46.hex_55.Thm_GlobalTheory_PeakWeight_eta_lower
import Theorems.hex_69.hex_58.Thm_GlobalTheory_PeakWeight_numerics
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_8f.hex_42.Thm_GlobalTheory_FinVolModes_Covers_trans
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_8c.hex_0f.Thm_GlobalTheory_ProperDiscontinuity_lact_one
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_48.hex_55.Thm_GlobalTheory_SaturationClosed_lact_one
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2f.hex_b7.Thm_GlobalTheory_T_chartBall_extend_by_zero_invariant
import Theorems.hex_14.hex_da.Thm_GlobalTheory_T_chartBall_weightPotential_density_bounds
import Theorems.hex_c6.hex_2a.Thm_GlobalTheory_T_dbarDeriv_cutoff_normSq_bound_annulus
import Theorems.hex_8e.hex_72.Thm_GlobalTheory_T_eventually_not_mem_chartBall_saturation
import Theorems.hex_91.hex_70.Thm_GlobalTheory_T_invariantExtension_measurable_contDiffOn_chart
import Theorems.hex_4f.hex_98.Thm_GlobalTheory_T_leviForm_cutoffLogWeight_lower_bound
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_oneF_mem
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_43.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_two_le_inf
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_0a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_lact_one
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_cb.hex_36.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_const_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_12.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_exists_cutoff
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PeakWeight
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.PeakWeight
theorem _root_.solution : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (x : Frame X.Ψ r), 0 < X.p0 → X.p0 < r → ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x → (∀ τ (a b : Fin r), (b : ℕ) = a + 1 → (b : ℕ) ≠ X.p0 → C1 * ((X.Ψ.card : ℝ) * r) ^ 8 ≤ (la τ a : ℝ) - la τ b) → (∀ τ (a b : Fin r), (a : ℕ) = 0 → (b : ℕ) = r - 1 → C1 * ((X.Ψ.card : ℝ) * r) ^ 8 ≤ (la τ b : ℝ) - la τ a) → (∀ γ ∈ X.Γ, ∀ z z' : ReciprocityTheory.L2DbarEstimates.V (ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → ‖z'‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → ∀ b ∈ Bor X.Ψ r, lact γ (ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z) = rmul (ReciprocityTheory.ChartRestriction.G.AR.Inst.cpt X x z') b → γ = 1) → ∃ (ρ c : ℝ) (F0 : V (nd X) → ℂ) (ψ : ℕ → Frame X.Ψ r → ℝ) (φ : ℕ → V (nd X) → ℝ) (h : V (nd X) → ℝ≥0∞), 0 < ρ ∧ ρ ≤ 1 / (100 * (r : ℝ) ^ 2) ∧ 0 < c ∧ Metric.closedBall (0 : V (nd X)) ρ ⊆ OmF X x ∧ muF X x (Metric.ball 0 (1 / (100 * (r : ℝ) ^ 2)) ∩ OmF X x) < ⊤ ∧ ContDiffOn ℝ ∞ F0 (OmF X x) ∧ (∀ z, ‖z‖ ≤ ρ / 2 → F0 z = 1) ∧ (∀ z, ρ ≤ ‖z‖ → F0 z = 0) ∧ (∀ z, ‖F0 z‖ ≤ 1) ∧ (∀ k, Measurable (ψ k)) ∧ (∀ k, ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ k (rmul y b) = ψ k y) ∧ (∀ k, ∀ γ ∈ X.Γ, ∀ y ∈ X.dom, ψ k (lact γ y) = ψ k y) ∧ (∀ k y, ψ k y ≤ 0) ∧ (∀ k, ∀ z ∈ OmF X x, φ k z = phla X la (cpt X x z) - (4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 + 1) * rhF X x z - Real.log (densF X x z) + ψ k (cpt X x z)) ∧ (∀ k, ContDiffOn ℝ ∞ (φ k) (OmF X x)) ∧ (∀ k, ∀ z ∈ OmF X x, ∀ ξ : Fin (nd X) → ℂ, 0 ≤ (leviV (nd X) (fun w => ((φ k w : ℝ) : ℂ)) z ξ).re) ∧ (∀ k, ∀ z ∈ OmF X x, φ (k + 1) z ≤ φ k z) ∧ Measurable h ∧ (∀ k, ∀ z ∈ OmF X x, ∀ ξ : Fin (nd X) → ℂ, ENNReal.ofReal (‖∑ j, wdb (nd X) j F0 z * (starRingEnd ℂ) (ξ j)‖ ^ 2) ≤ h z * ENNReal.ofReal (leviV (nd X) (fun w => ((φ k w : ℝ) : ℂ)) z ξ).re) ∧ (∀ k, ∫⁻ z in OmF X x, h z * ENNReal.ofReal (Real.exp (-φ k z)) ≤ ENNReal.ofReal (Real.exp (C1 * ((∑ τ, ∑ a, |(la τ a : ℝ)|) + ((X.Ψ.card : ℝ) * r) ^ 8))) * muF X x (Metric.ball 0 ρ ∩ OmF X x)) ∧ (∀ z ∈ Metric.ball (0 : V (nd X)) ρ, Real.exp (-phla X la (cpt X x z)) * Real.exp ((4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 + 1) * rhF X x z) ≤ Real.exp (C1 * ((∑ τ, ∑ a, |(la τ a : ℝ)|) + ((X.Ψ.card : ℝ) * r) ^ 8))) ∧ (∀ w ∈ Metric.ball (0 : V (nd X)) (ρ / 2), ENNReal.ofReal (c * ‖w‖ ^ (-(2 * (nd X : ℝ)))) ≤ ⨆ k, ENNReal.ofReal (Real.exp (-ψ k (cpt X x w)))) ∧ (∀ w ∈ Metric.ball (0 : V (nd X)) (ρ / 2), ENNReal.ofReal (c * ‖w‖ ^ (-(2 * (nd X : ℝ)))) ≤ ⨆ k, ENNReal.ofReal (Real.exp (-φ k w))) := by
  obtain ⟨χ, A, hA, hχ, hχr, hχ1, hχ0, hd1, hd2⟩ := exists_cutoff
  refine ⟨8 + 80000 * (13 * A + 20 + A ^ 2), by positivity, ?_⟩
  intro E _ _ _ r X la x hp0 hp1 hx hg1 hg2 hinj
  set C1 : ℝ := 8 + 80000 * (13 * A + 20 + A ^ 2) with hC1
  have hC8 : 8 ≤ C1 := le_add_of_nonneg_right (by positivity)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (hp0.trans hp1)
  have hf1 := one_le_card X
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := numerics hf1 hr1
  have hD := nd_le X
  set f : ℝ := (X.Ψ.card : ℝ) with hf
  set T : ℝ := (f * r) ^ 8 with hT
  set S : ℝ := ∑ τ, ∑ a, |(la τ a : ℝ)| with hS
  have hS0 : 0 ≤ S := by positivity
  set bb : ℝ := 4 * f * (r : ℝ) ^ 2 + 1 with hbb
  have hbb0 : 0 ≤ bb := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (200 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρR : ρ < 1 / (100 * (r : ℝ) ^ 2) := by
    rw [hρ]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [show (0 : ℝ) < (r : ℝ) ^ 2 by positivity])
  have hρ2 : 1 / ρ ^ 2 = 40000 * (r : ℝ) ^ 4 := by rw [hρ]; field_simp; norm_num
  have hsz := fun (z : V (nd X)) (hz : ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2)) => GlobalTheory.T.chartBall_weightPotential_density_bounds E r X la x z hx hz
  have hdom : ∀ z : V (nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → z ∈ OmF X x := fun z hz => (hsz z hz).1
  choose ψ ha hb hl hrm using fun k : ℕ => GlobalTheory.T.chartBall_extend_by_zero_invariant E r X x _ hx hdom hinj (eta (nd X) χ ρ k)
  have hcpt : ∀ k (z : V (nd X)), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → ψ k (cpt X x z) = eta (nd X) χ ρ k z := by
    intro k z hz
    have := ha k 1 X.Γ.one_mem _ (ExtFPf.oneF_mem X) z hz
    rwa [ExtFPf.rmul_oneF, KU.lact_one] at this
  have hb' : ∀ k y, (¬ ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ z : V (nd X), ‖z‖ ≤ ρ ∧
      y = lact γ (rmul (cpt X x z) b)) → ψ k y = 0 := by
    intro k y hy
    by_cases hc : ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ z : V (nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) ∧
      y = lact γ (rmul (cpt X x z) b)
    · obtain ⟨γ, hγ, b, hbB, z, hz, e⟩ := hc
      rw [e, ha k γ hγ b hbB z hz]
      refine eta_zero hχ0 hρ0 k (not_lt.1 fun h => hy ⟨γ, hγ, b, hbB, z, h.le, e⟩)
    · exact hb k y hc
  have hηs : ∀ k, ContDiff ℝ ∞ (eta (nd X) χ ρ k) := fun k =>
    contDiff_const.mul (contDiff_eta hχ ρ (by positivity))
  have hsm := fun k => GlobalTheory.T.invariantExtension_measurable_contDiffOn_chart E r X x ρ _ _ (ψ k) hx hρR hdom (hηs k) (ha k) (hb' k)
    (GlobalTheory.T.eventually_not_mem_chartBall_saturation E r X x ρ fun w hw => hdom w (hw.trans hρR.le))
  have hlevi := fun k : ℕ => levi_lower X hx hp0 hp1 la (g := C1 * T) (bb := bb)
    (K := nd X * ((13 * A + 20) / ρ ^ 2)) (M := A ^ 2 / ρ ^ 2) (ρ := ρ) (by positivity) hbb0
    (by positivity) (by positivity)
    (margin_num hA hρ2 hD n1 n2 n4 n6 n7)
    hρR hg1 hg2 (η := eta (nd X) χ ρ k) (ψ := ψ k)
    (fun z ξ => by
      have h := GlobalTheory.T.leviForm_cutoffLogWeight_lower_bound χ A hχ hχr hχ1 hχ0 hd1 hd2 (nd X) ρ (1 / ((k : ℝ) + 1)) hρ0 (by positivity)
        (delta_le k) z ξ
      have h2 : ContDiffAt ℝ 2 (fun w : V (nd X) => χ (‖w‖ ^ 2 / ρ ^ 2) *
          Real.log ((‖w‖ ^ 2 / ρ ^ 2 + 1 / ((k : ℝ) + 1)) / 2)) z :=
        (contDiff_eta hχ ρ (by positivity)).contDiffAt.of_le HE.two_le_inf
      unfold eta
      rw [Y.LocalMaximumSecondDerivative.leviV_ofReal_const_mul _ h2, Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (nd X))
      linarith)
    (ha k) (hb' k) (hl k) (hrm k) (hsm k).2
  have hψcase : ∀ y, (∃ z, ∀ k, ψ k y = eta (nd X) χ ρ k z) ∨ ∀ k, ψ k y = 0 := by
    intro y
    by_cases hc : ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ z : V (nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) ∧
      y = lact γ (rmul (cpt X x z) b)
    · obtain ⟨γ, hγ, b, hbB, z, hz, e⟩ := hc
      exact Or.inl ⟨z, fun k => by rw [e, ha k γ hγ b hbB z hz]⟩
    · exact Or.inr fun k => hb k y hc
  have hbf : bb * f ≤ 5 * T := by rw [hbb]; linarith
  have hrh : ∀ z : V (nd X), ‖z‖ ≤ 1 / (100 * (r : ℝ) ^ 2) → |bb * rhF X x z| ≤ bb * f := fun z hz => by
    rw [abs_mul, abs_of_nonneg hbb0]
    exact mul_le_mul_of_nonneg_left (hsz z hz).2.2.1 hbb0
  have hST : S + 8 * T ≤ C1 * (S + T) := by
    have := mul_le_mul_of_nonneg_right hC8 (show 0 ≤ S + T by linarith)
    linarith
  have hhalf : ∀ k (w : V (nd X)), ‖w‖ < ρ / 2 → ψ k (cpt X x w) =
      nd X * Real.log ((‖w‖ ^ 2 / ρ ^ 2 + 1 / ((k : ℝ) + 1)) / 2) := by
    intro k w hw
    rw [hcpt k w (by linarith), eta, hχ1 _ (quarter hρ0 (norm_nonneg w) hw.le), one_mul]
  set c0 : ℝ := Real.exp (-(S + bb * f + f * r)) with hc0
  refine ⟨ρ, c0 * ρ ^ (2 * nd X), fun w => ((χ (‖w‖ ^ 2 / ρ ^ 2) : ℝ) : ℂ), ψ,
    fun k w => phla X la (cpt X x w) - bb * rhF X x w - Real.log (densF X x w) + ψ k (cpt X x w),
    {w : V (nd X) | ρ / 2 ≤ ‖w‖ ∧ ‖w‖ < ρ}.indicator (fun _ => (1 : ℝ≥0∞)), hρ0, hρR.le, by positivity,
    fun z hz => hdom z ((mem_closedBall_zero_iff.1 hz).trans hρR.le), muF_ball_lt_top X hx,
    (Complex.ofRealCLM.contDiff.comp (contDiff_cut hχ ρ)).contDiffOn, fun z hz => ?_, fun z hz => ?_,
    fun z => ?_, fun k => (hsm k).1, fun k y _ b hbB => hrm k y b hbB, fun k γ hγ y _ => hl k γ hγ y,
    fun k y => ?_, fun k z _ => rfl, fun k => weight_smooth X hx la bb (hsm k).2, fun k z hz ξ => ?_,
    fun k z hz => ?_, ?_, fun k z hz ξ => ?_, fun k => ?_, fun z hz => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · simp only
    rw [hχ1 _ (quarter hρ0 (norm_nonneg z) hz), Complex.ofReal_one]
  · simp only
    rw [hχ0 _ (by rw [one_le_div (by positivity)]; gcongr), Complex.ofReal_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχr _).1]
    exact (hχr _).2
  · rcases hψcase y with ⟨z, h⟩ | h
    · rw [h]; exact eta_nonpos hχr hχ0 ρ k z
    · rw [h]
  · rw [weight_levi X hx la bb (hsm k).2 hz]
    exact (hlevi k).2 z hz ξ
  · have : ψ (k + 1) (cpt X x z) ≤ ψ k (cpt X x z) := by
      rcases hψcase (cpt X x z) with ⟨z', h⟩ | h
      · rw [h, h]; exact eta_succ_le hχr ρ k z'
      · rw [h, h]
    simp only
    linarith
  · refine measurable_const.indicator ?_
    exact (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  · have h := GlobalTheory.T.dbarDeriv_cutoff_normSq_bound_annulus χ A hχ hχr hχ1 hχ0 hd1 (nd X) ρ hρ0 z ξ
    by_cases hz' : ρ / 2 ≤ ‖z‖ ∧ ‖z‖ < ρ
    · rw [if_pos hz'] at h
      rw [Set.indicator_of_mem (by exact hz'), one_mul, weight_levi X hx la bb (hsm k).2 hz]
      exact ENNReal.ofReal_le_ofReal (h.trans ((hlevi k).1 z (hz'.2.trans hρR) ξ))
    · rw [if_neg hz'] at h
      rw [ENNReal.ofReal_eq_zero.2 h]
      exact zero_le
  · refine annulus_integral X x (Real.exp_pos _).le fun z h1 h2 => ?_
    have hz := (h2.trans hρR).le
    obtain ⟨-, s1, -, -, s4⟩ := hsz z hz
    have s5 := eta_lower hχr hρ0 k h1
    conv_rhs => rw [← Real.exp_log s4, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    beta_reduce
    rw [hcpt k z hz]
    linarith [(abs_le.1 s1).1, (abs_le.1 (hrh z hz)).2]
  · have hz' := ((mem_ball_zero_iff.1 hz).trans hρR).le
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith [(abs_le.1 (hsz z hz').2.1).1, (abs_le.1 (hrh z hz')).2]
  · refine pole hρ0 (Real.exp_pos _).le w _ fun k => ?_
    rw [hhalf k w (mem_ball_zero_iff.1 hw)]
    refine mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ S + bb * f + f * r := by positivity
    linarith
  · refine pole hρ0 (Real.exp_pos _).le w _ fun k => ?_
    have hw' : ‖w‖ < ρ / 2 := mem_ball_zero_iff.1 hw
    have hw2 : ‖w‖ ≤ 1 / (100 * (r : ℝ) ^ 2) := by linarith
    simp only
    rw [hhalf k w hw', ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith [(abs_le.1 (hsz w hw2).2.1).2, (abs_le.1 (hrh w hw2)).1, (abs_le.1 (hsz w hw2).2.2.2.1).1]
end GlobalTheory.PeakWeight
