-- Prove2me | solution 1 for GlobalTheory.ArchInputs.archAt_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:06:59.533232+00:00
-- url     : https://prove2.me/submissions/efca6203-3509-414f-a3c8-2c27a78de28c

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_c5.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CurvNumStatementPf
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Definitions.hex_4c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MarginsOfGaps
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBaseEmbeddingReadingForms
import Definitions.hex_67.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsHomogeneousAevalEqZero
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemSpanCuspReadingsIffComponents
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
import Theorems.hex_1f.hex_9a.Thm_GlobalTheory_ArchInputs_phi_nonneg
import Theorems.hex_8b.hex_34.Thm_GlobalTheory_ArchInputs_phi_inv
import Theorems.hex_93.hex_68.Thm_GlobalTheory_ArchInputs_phi_lower
import Theorems.hex_54.hex_01.Thm_GlobalTheory_ArchInputs_phi_le
import Theorems.hex_2b.hex_97.Thm_GlobalTheory_ArchInputs_decay_threshold
import Theorems.hex_e3.hex_fe.Thm_GlobalTheory_ArchInputs_gaps_all
import Theorems.hex_6a.hex_97.Thm_GlobalTheory_ArchInputs_margin_numbers
import Theorems.hex_ee.hex_c1.Thm_GlobalTheory_ArchInputs_finrank_host
import Theorems.hex_bc.hex_00.Thm_GlobalTheory_ArchInputs_f_pos
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ArchInputs_two_mul_dimY
import Theorems.hex_64.hex_b7.Thm_GlobalTheory_ArchInputs_wt_ext
import Theorems.hex_b3.hex_18.Thm_GlobalTheory_ArchInputs_homRel_of_cusp
import Theorems.hex_62.hex_56.Thm_GlobalTheory_ArchInputs_pow_mem_cusp
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_af.hex_85.Thm_Formalism_MainNotions_Gaps_T0_SumDat_rr_nonneg
import Theorems.hex_ef.hex_13.Thm_Formalism_MainNotions_Gaps_T0_wt_ext
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_1f.hex_96.Thm_GlobalTheory_FrameThetaCompare_base_psi_levi_lower_bound
import Theorems.hex_01.hex_9a.Thm_GlobalTheory_FrameThetaCompare_base_psi_weighted_cf
import Theorems.hex_24.hex_eb.Thm_GlobalTheory_FrameThetaCompare_card_pos
import Theorems.hex_a2.hex_5b.Thm_GlobalTheory_FrameThetaCompare_frame_theta_const_pos
import Theorems.hex_0e.hex_d0.Thm_GlobalTheory_FrameThetaCompare_frame_theta_weight_pos
import Theorems.hex_d7.hex_20.Thm_GlobalTheory_FrameThetaCompare_posF
import Theorems.hex_15.hex_cf.Thm_GlobalTheory_FrameThetaCompare_posL
import Theorems.hex_05.hex_5b.Thm_GlobalTheory_FrameThetaCompare_w_nz
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_de.hex_63.Thm_GlobalTheory_RunWeightDom_run_weight_dom
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ae.hex_a5.Thm_GlobalTheory_Shares_WtDic_weights_dictionary
import Theorems.hex_87.hex_58.Thm_GlobalTheory_Shares_exists_isRdgU
import Theorems.hex_29.hex_4b.Thm_GlobalTheory_Shares_margins_of_gaps
import Theorems.hex_8f.hex_0f.Thm_GlobalTheory_Shares_span_readings_components
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_1e.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_curvNumStatement_holds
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
import Theorems.hex_20.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TwoSidedBoostBounds_c_pos
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
noncomputable section
open GlobalTheory GlobalTheory.ArchInputs
namespace GlobalTheory.ArchInputs
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CR CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ) (CRm c : ℝ) (N : ℕ) (w : Fin N → (recB h.toLawsCore).Cusp j wL) (i : ℕ) (et : (recB h.toLawsCore).Cusp j (etWt D j i)) (w1 w2 : WeightFamilies.Wt D j) (th1 : (recB h.toLawsCore).Cusp j w1) (th2 : (recB h.toLawsCore).Cusp j w2), FamilyHypotheses.HypPage large₂ (recPJ h j hj) H C2 A2 CR CT ka wL wF Tn nP nW h0 → j < D.R.m → 8 ≤ D.R.r → 0 < c → (Tn : ℝ) * c * g0 D ≤ 1 → 1 ≤ WeightFamilies.RRv D CRm → (D.R.r : ℝ) * (1 + WeightFamilies.c1 D CRm Tn c j / (1 / (2 * (5 : ℝ) ^ 4 * |(NumberField.discr D.host.E : ℝ)| ^ ((1 : ℝ) / D.R.f)))) ≤ 2 * Tn → 2 ≤ WeightFamilies.dimY D j → 0 < i → IsDoubledWeightWithShift wL w1 nW → IsG2 wL wF w2 → (∀ k : (T.U j T.σ₀).Comp, ∀ x ∈ ((T.U j T.σ₀).X k).dom, ∃ a, rdR h j (w a) k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ x ∈ ((T.U j T.σ₀).X k).dom, rdR h j et k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ x ∈ ((T.U j T.σ₀).X k).dom, rdR h j th1 k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ x ∈ ((T.U j T.σ₀).X k).dom, rdR h j th2 k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ G : (recB h.toLawsCore).Cusp j wF, ∃ x ∈ ((T.U j T.σ₀).X k).dom, rdR h j G k x ≠ 0) → (∀ k : (T.U j T.σ₀).Comp, ∃ th K : ℝ, 0 < th ∧ ∀ x ∈ ((T.U j T.σ₀).X k).dom, Real.exp (-(2 * c * ReciprocityTheory.ChartRestriction.G.I2.phiFD ((T.U j T.σ₀).X k) th x)) ≤ K * ∑ i, ((T.U j T.σ₀).X k).pnorm (laR T j wL k) (rdR h j (w i) k) x ^ 2) → (∀ k : (T.U j T.σ₀).Comp, ∃ th K : ℝ, 0 < th ∧ ∀ x ∈ ((T.U j T.σ₀).X k).dom, ((T.U j T.σ₀).X k).pnorm (laR T j (etWt D j i) k) (rdR h j et k) x ^ 2 ≤ K * Real.exp (-(2 * (i : ℝ) * ReciprocityTheory.ChartRestriction.G.I2.phiFD ((T.U j T.σ₀).X k) th x))) → (∀ k : (T.U j T.σ₀).Comp, BasePotentialExistence ((T.U j T.σ₀).X k) (de2W ((T.U j T.σ₀).X k)) D.R.r (1 / (2 * (5 : ℝ) ^ 4 * |(NumberField.discr D.host.E : ℝ)| ^ ((1 : ℝ) / D.R.f)))) → Nonempty (ArchAt h j w wF Tn (WeightFamilies.c1 D CRm Tn c j)) := by
  intro D T h j hj large₂ H C2 A2 CR CT ka wL wF Tn nP nW h0 CRm c N w i et w1 w2 th1 th2 hP hjm hr hc hTc hRR hrr hD2 hi
    hG1 hG2 hw het hth1 hth2 hthp hI1 hI2 hPsi
  obtain ⟨R, e, hR⟩ := GlobalTheory.Shares.exists_isRdgU D T h j hj (SecNorm.sup _)
  have hSS := fun u => (GlobalTheory.Shares.span_readings_components D T h j hj _ R e hR u).2.2
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hIsL, -, -, hT0, -, -, -, -, -, hT11, -⟩, -⟩ := id hP
  have hLn : wL.n = nW := hIsL.1
  have hf := f_pos D
  have hq : 0 < (D.R.sigW j).2 := by simp only [Ranks.sigW]; omega
  have hqr : (D.R.sigW j).2 < D.R.r := by
    have := hj.1; have := D.R.m_add_three_le_k
    simp only [Ranks.r, Ranks.sigW]; omega
  have hg2 : g0 D = 2 * (g0 D / 2) := by unfold g0; omega
  have hg1 : 1 ≤ g0 D / 2 := by unfold g0; omega
  have hn1 : 1 ≤ i * (g0 D / 2) := Nat.mul_pos hi hg1
  have hW1 : wadd w1 (wscalar D j 2 even_two) = wsmul 2 wL :=
    wt_ext j (by funext τ a; simp [wadd, wsmul, wscalar, hG1.2.1]) (by funext τ a; simp [wadd, wsmul, wscalar, hG1.2.2])
      (by simp [wadd, wsmul, wscalar, hG1.1, hLn])
  have hW2 : wadd w2 wF = wsmul (WeightFamilies.dimY D j + 4) wL :=
    wt_ext j (by funext τ a; exact hG2.2.1 τ a) (by funext τ a; exact hG2.2.2 τ a) hG2.1
  have hW3 : wadd (etWt D j i) (wsmul (i * (g0 D / 2)) w1) = wsmul (2 * (i * (g0 D / 2))) wL := by
    refine wt_ext j ?_ ?_ ?_
    · funext τ a; simp only [wadd, wsmul, wscalar, etWt, hG1.2.1]; ring
    · funext τ a; simp only [wadd, wsmul, wscalar, etWt, hG1.2.2]; ring
    · change g0 D * i + i * (g0 D / 2) * w1.n = 2 * (i * (g0 D / 2)) * wL.n
      have h1 := hG1.1
      rw [hLn, show 2 * (i * (g0 D / 2)) * nW = i * (g0 D / 2) * (2 * nW) by ring, ← h1]
      nth_rewrite 1 [hg2]
      ring
  have hc1 : (Tn : ℝ) * c * (2 * D.R.f) ≤ WeightFamilies.c1 D CRm Tn c j := by
    unfold WeightFamilies.c1 WeightFamilies.dP WeightFamilies.rho
    have a1 : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf
    have a2 : (1 : ℝ) ≤ (D.R.sigW j).2 := by exact_mod_cast hq
    have a3 : (0 : ℝ) ≤ (Tn : ℝ) * c * (2 * D.R.f) := by positivity
    have a4 : (1 : ℝ) ≤ WeightFamilies.RRv D CRm * (D.R.f * ((D.R.sigW j).2 : ℝ) ^ 3) :=
      one_le_mul_of_one_le_of_one_le hRR (one_le_mul_of_one_le_of_one_le a1 (one_le_pow₀ a2))
    have := mul_le_mul_of_nonneg_left a4 a3
    push_cast
    linarith
  have hc1' : 0 < WeightFamilies.c1 D CRm Tn c j := lt_of_lt_of_le (by positivity) hc1
  have key : ∀ k : (T.U j T.σ₀).Comp, ∃ (Xa : ArchInM ((T.U j T.σ₀).X k)) (hN : Xa.N = N),
      Xa.L = laR T j wL k ∧ Xa.Fp = laR T j wF k ∧ Xa.T = Tn ∧ Xa.c1 = WeightFamilies.c1 D CRm Tn c j ∧
      (∀ a, Xa.w a = rdR h j (w (Fin.cast hN a)) k) ∧ RelIn T.σ₀ ((T.U j T.σ₀).X k) Xa ∧
      Margins ((T.U j T.σ₀).X k) Xa := by
    intro k
    obtain ⟨ladd, lsmul, -, let', hnd, hp0, hcard, tt, htt⟩ := GlobalTheory.Shares.WtDic.weights_dictionary D T h j hj k
    obtain ⟨hsL, hsL2, hgap⟩ := GlobalTheory.RunWeightDom.run_weight_dom D T h j hj large₂ H C2 A2 CR CT ka wL wF Tn nP nW h0 hP hjm hr k
    rw [← hnd] at hgap
    obtain ⟨g1, g2, g3⟩ := gaps_all _ _ _ Tn hsL hgap
    have hr0 : (0 : ℝ) < D.R.r := by positivity
    obtain ⟨q1, q2, q3⟩ := curvNumStatement_holds D.R.r ((T.U j T.σ₀).X k) (laR T j wL k) (de2W _) (laR T j wF k) Tn D.R.r
      (1 / 4) (by norm_num) hr0 (by positivity) hsL hsL2 (by
        rintro t (rfl | rfl)
        · exact g3 _ (by simp) (by simp)
        · exact g3 _ (by positivity) (le_of_eq (by field_simp)))
    have hde : laR T j (wscalar D j 2 even_two) k = de2W _ := by
      funext τ a
      rw [htt]
      simp [wscalar, ext0, de2W]
    have e1 : laR T j w1 k = 2 • laR T j wL k - de2W _ := by
      rw [← lsmul, ← hW1, ladd, hde, add_sub_cancel_right]
    have e2 : laR T j w2 k = (nd ((T.U j T.σ₀).X k) + 4) • laR T j wL k - laR T j wF k := by
      rw [← lsmul, hnd, ← hW2, ladd, add_sub_cancel_right]
    obtain ⟨th, K, hth, hK⟩ := hI1 k
    obtain ⟨th', K', hth', hK'⟩ := hI2 k
    obtain ⟨G, hG⟩ := hthp k
    obtain ⟨ps0, s1, s2, s3, s4⟩ := hPsi k
    have hfE : ReciprocityTheory.ChartRestriction.G.I2.PT.f D.host.E = D.R.f := finrank_host D
    have hdisc : (0 : ℝ) < |(NumberField.discr D.host.E : ℝ)| :=
      abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero D.host.E)
    let Xa : ArchInM ((T.U j T.σ₀).X k) :=
      { L := laR T j wL k
        de := de2W _
        Fp := laR T j wF k
        T := Tn
        i := i
        g0 := g0 D
        N := N
        c := c
        c1 := WeightFamilies.c1 D CRm Tn c j
        a1 := 1 / (2 * (5 : ℝ) ^ 4 * |(NumberField.discr D.host.E : ℝ)| ^ ((1 : ℝ) / D.R.f))
        rr := D.R.r
        n_ge := by rw [hnd]; exact hD2
        T_ge := by rw [hnd]; exact hT11
        i_pos := hi
        genus_pos := by omega
        c_pos := hc
        frame_theta_const_pos := hc1'
        frame_theta_weight_pos := by positivity
        rr_nonneg := hr0.le
        Tcg0 := hTc
        rr_le := hrr
        w := fun a => rdR h j (w a) k
        w_van := fun a => hSS wL (w a) k
        w_nz := hw k
        ph := ReciprocityTheory.ChartRestriction.G.I2.phiFD _ th
        ph_inv := phi_inv _ (by omega) th
        ph_nonneg := fun x _ => phi_nonneg _ th x
        p1 := phi_lower _ (by rw [hfE]; exact hf) hth
        p2 := fun x _ => by
          have a1 := mul_le_mul_of_nonneg_left (phi_le _ th x) (show 0 ≤ (Tn : ℝ) * c by positivity)
          rw [hfE, ← mul_div_assoc] at a1
          exact a1.trans (div_le_div_of_nonneg_right hc1 (sq_nonneg _))
        p3 := ⟨K, hK⟩
        et := rdR h j et k
        genus_even := ⟨g0 D / 2, by omega⟩
        et_sec := by rw [← let']; exact (hSS _ et k).1.1.1
        et_ne := het k
        p4 := by rw [← let']; exact decay_threshold _ th hth' i _ K' hK'
        th1 := rdR h j th1 k
        firstTheta_vanishes := by rw [← e1]; exact hSS _ th1 k
        firstTheta_ne_zero := hth1 k
        th2 := rdR h j th2 k
        secondTheta_vanishes := by rw [← e2]; exact hSS _ th2 k
        secondTheta_ne_zero := hth2 k
        thp := rdR h j G k
        thp_van := hSS _ G k
        thp_ne := hG
        ps0 := ps0
        potential_invariant := s1
        potential_smooth := s2
        base_psi_levi_lower_bound := s3
        base_psi_weighted_cf := s4
        posL := q1
        posLde := q2
        posF := ⟨1 / 4, by norm_num, q3⟩ }
    refine ⟨Xa, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ⟨fun jj => ?_, fun jj => ?_⟩, ?_⟩
    · exact homRel_of_cusp h j hj wL (by rw [hnd]) (fun a => (w (jj a)).1) (fun a => cutR_le T.C j _ (w (jj a)).2) k _
        fun _ _ => rfl
    · refine homRel_of_cusp h j hj (wsmul (2 * (i * (g0 D / 2))) wL) (by rw [hnd])
        (Fin.cons (et.1 * th1.1 ^ (i * (g0 D / 2))) fun a => (w (jj a)).1 ^ (2 * (i * (g0 D / 2)))) (fun a => ?_) k _
        fun a x => ?_
      · refine Fin.cases ?_ (fun a => ?_) a
        · rw [Fin.cons_zero, ← hW3]
          exact h.toLawsCore.mul j hj _ _ _ (cutR_le T.C j _ et.2) _ (pow_mem_cusp h j hj _ (cutR_le T.C j _ th1.2) hn1)
        · rw [Fin.cons_succ]
          exact pow_mem_cusp h j hj _ (cutR_le T.C j _ (w (jj a)).2) (by omega)
      · refine Fin.cases ?_ (fun a => ?_) a
        · rw [Fin.cons_zero, Fin.cons_zero, map_mul, map_pow]; rfl
        · rw [Fin.cons_succ, Fin.cons_succ, map_pow]; rfl
    · have hu : 2 * (D.R.f * min (D.R.sigW j).2 (D.R.r - (D.R.sigW j).2)) ≤ D.R.f * D.R.r := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      obtain ⟨m1, m2, m3, m4⟩ := margin_numbers (f := D.R.f) (r := D.R.r) (D := WeightFamilies.dimY D j) (T := Tn)
        (u := ((D.R.f * min (D.R.sigW j).2 (D.R.r - (D.R.sigW j).2) : ℕ) : ℝ)) (by exact_mod_cast hf)
        (by exact_mod_cast hr) (two_mul_dimY j hj) (by exact_mod_cast hT11) (Nat.cast_nonneg _) (by exact_mod_cast hu)
      refine GlobalTheory.Shares.margins_of_gaps _ _ _ Xa (by rw [hp0]; exact hq) (by rw [hp0]; exact hqr)
        (by obtain ⟨τ, hτ⟩ := Finset.card_pos.1 (hcard.symm ▸ hf); exact ⟨⟨τ, hτ⟩⟩) rfl hsL g1
        (5 * D.R.f * (D.R.r : ℝ) ^ 2) (19 / 5 * Tn) (19 / 10 * Tn) (by rw [hcard]; exact m1) g2 m2 ?_ m4
      rw [hcard, hp0, hnd]
      exact m3
  choose Xa hN h1 h2 h3 h4 h5 h6 h7 using key
  exact ⟨⟨Xa, fun k => (GlobalTheory.Shares.WtDic.weights_dictionary D T h j hj k).2.2.2.2.1, hN, h1, h2, h3, h4, h5, h6, h7⟩⟩
end GlobalTheory.ArchInputs
