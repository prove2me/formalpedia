-- Prove2me | solution 1 for GlobalTheory.LKTorus.finite_doubleCoset_of_involutive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:01:07.155579+00:00
-- url     : https://prove2.me/submissions/b700aa6e-ff81-45c9-8174-05f768c2a8c5

import Mathlib
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
import Definitions.hex_6c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceUnitsBasisOfNbhdsStatement
import Definitions.hex_83.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosetsStatement
import Definitions.hex_f3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecompositionStatement
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFiniteIdeleFactorizationStatement
import Definitions.hex_af.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalIdeleIntegralIffUnitStatement
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNormsStatement
import Definitions.hex_b8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetOfInvolutive
import Theorems.hex_0f.hex_d8.Thm_GlobalTheory_LKTorus_cover_of_label
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_4e.hex_6e.Thm_Formalism_L2_G_Cmp_yK_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_29.hex_1d.Thm_Formalism_L2_Ker_LLz_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_mul
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_7c.hex_01.Thm_Formalism_MainNotions_G_CmpJ_scaleE_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d4.hex_65.Thm_GlobalTheory_LKTorus_conjId_mem_intU
import Theorems.hex_69.hex_3e.Thm_GlobalTheory_LKTorus_conjId_ratId
import Theorems.hex_be.hex_99.Thm_GlobalTheory_LKTorus_idF_map_algebraMap
import Theorems.hex_a5.hex_cb.Thm_GlobalTheory_LKTorus_idF_mem_intU
import Theorems.hex_e8.hex_40.Thm_GlobalTheory_LKTorus_ratId_mem_simTA
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_41.hex_50.Thm_GlobalTheory_T_congruence_units_basis_of_nbhds
import Theorems.hex_4b.hex_d9.Thm_GlobalTheory_T_fixed_units_finitely_many_norms
import Theorems.hex_df.hex_50.Thm_GlobalTheory_T_ideles_finite_class_decomposition
import Theorems.hex_a1.hex_6d.Thm_GlobalTheory_T_integral_units_finite_cosets
import Theorems.hex_85.hex_49.Thm_GlobalTheory_T_principal_idele_integral_iff_unit
import Theorems.hex_42.hex_4c.Thm_GlobalTheory_T_rational_finite_idele_factorization
import Theorems.hex_aa.hex_d0.Thm_GlobalTheory_TwU_DatLoc_mul
import Theorems.hex_b6.hex_c1.Thm_GlobalTheory_TwV_Xc_ClsPow_conjId_mem_intU
import Theorems.hex_44.hex_2d.Thm_GlobalTheory_TwV_Xc_ClsPow_conjId_ratId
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
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.G.Cmp.yK_apply
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.G.CmpJ.scaleE_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus
namespace GlobalTheory.LKTorus
theorem _root_.solution (L : Type) [Field L] [NumberField L] (c : L →ₐ[ℚ] L)
    (hc : ∀ x, c (c x) = x) :
    letI : Algebra (FiniteAdeleRing (𝓞 ℚ) ℚ) (AfE ℚ L) := Algebra.TensorProduct.rightAlgebra
    letI : TopologicalSpace (AfE ℚ L) := moduleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (AfE ℚ L)
    ∀ U : Subgroup (simTA L c), IsOpen (U : Set (simTA L c)) →
      Finite (DoubleCoset.Quotient (ratT L c : Set (simTA L c)) (U : Set (simTA L c))) := by
  letI : Algebra (FiniteAdeleRing (𝓞 ℚ) ℚ) (AfE ℚ L) := Algebra.TensorProduct.rightAlgebra
  letI : TopologicalSpace (AfE ℚ L) := moduleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (AfE ℚ L)
  intro U hU
  classical

  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU
  have h1V : (1 : (AfE ℚ L)ˣ) ∈ V := by
    have h : (1 : simTA L c) ∈ (U : Set (simTA L c)) := one_mem U
    rw [← hVU] at h
    exact h
  obtain ⟨N, hN, hNV⟩ := GlobalTheory.T.congruence_units_basis_of_nbhds L V hV h1V
  have hcongU : ∀ (x : (AfE ℚ L)ˣ) (hx : x ∈ simTA L c), x ∈ congN ℚ L N → (⟨x, hx⟩ : simTA L c) ∈ U := by
    intro x hx hxN
    have h : (⟨x, hx⟩ : simTA L c) ∈ Subtype.val ⁻¹' V := hNV x hxN
    rw [hVU] at h
    exact h

  obtain ⟨S₃, hS₃⟩ := GlobalTheory.T.ideles_finite_class_decomposition L
  let B1 : Subgroup (AfE ℚ L)ˣ := (ratId ℚ L).range ⊔ intU ℚ L
  obtain ⟨S₁, hS₁T, hS₁⟩ := cover_of_label S₃ (simTA L c) B1 Set.univ (fun x s => s⁻¹ * x ∈ B1)
    (fun x _ _ => by
      obtain ⟨s, hs, a, k, hk, rfl⟩ := hS₃ x
      refine ⟨s, hs, ?_⟩
      rw [mul_assoc, inv_mul_cancel_left]
      exact mul_mem (Subgroup.mem_sup_left ⟨a, rfl⟩) (Subgroup.mem_sup_right hk))
    (fun x y s _ _ _ _ hx hy => by
      have e : y⁻¹ * x = (s⁻¹ * y)⁻¹ * (s⁻¹ * x) := by group
      rw [e]
      exact mul_mem (inv_mem hy) hx)

  obtain ⟨S₆, hS₆⟩ := GlobalTheory.T.fixed_units_finitely_many_norms L c hc
  let B2 : Subgroup (AfE ℚ L)ˣ := (simT ℚ c).map (ratId ℚ L) ⊔ intU ℚ L
  let lab : (AfE ℚ L)ˣ → L → Prop := fun y f => ∃ (a : Lˣ) (k : (AfE ℚ L)ˣ) (r : ℚˣ) (η : Lˣ),
    k ∈ intU ℚ L ∧ IsIntegral ℤ (η : L) ∧ IsIntegral ℤ ((η⁻¹ : Lˣ) : L) ∧ y = ratId ℚ L a * k ∧
      (a : L) * c a = algebraMap ℚ L r * (f * ((η : L) * c η))
  have hlab : ∀ y ∈ (B1 : Set (AfE ℚ L)ˣ), y ∈ simTA L c → ∃ f ∈ S₆, lab y f := by
    intro y hy hyT
    obtain ⟨z, ⟨a, rfl⟩, k, hk, rfl⟩ := Subgroup.mem_sup.1 hy
    obtain ⟨t, ht⟩ := hyT
    obtain ⟨r, u, hu1, hu2, rfl⟩ := GlobalTheory.T.rational_finite_idele_factorization t
    let ε : Lˣ := a * Units.map (c : L →+* L).toMonoidHom a * (Units.map (algebraMap ℚ L).toMonoidHom r)⁻¹
    have key : ratId ℚ L ε = idF ℚ L u * (k * conjId c k)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      have e1 : ratId ℚ L ε * (k * conjId c k) =
          (ratId ℚ L a * k * conjId c (ratId ℚ L a * k)) * (ratId ℚ L (Units.map (algebraMap ℚ L).toMonoidHom r))⁻¹ := by
        simp only [ε, map_mul, map_inv, conjId_ratId]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      rw [e1, ht, map_mul, idF_map_algebraMap, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
    have hεU : ratId ℚ L ε ∈ intU ℚ L := by
      rw [key]
      exact mul_mem (idF_mem_intU L hu1 hu2) (inv_mem (mul_mem hk (conjId_mem_intU L c hk)))
    obtain ⟨hε1, hε2⟩ := (GlobalTheory.T.principal_idele_integral_iff_unit L ε).1 hεU
    have hεc : c (ε : L) = ε := by
      simp only [ε, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe,
        RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_inv₀, hc,
        AlgHom.commutes]
      ring
    obtain ⟨f, hf, η, hη1, hη2, hεf⟩ := hS₆ ε hε1 hε2 hεc
    refine ⟨f, hf, a, k, r, η, hk, hη1, hη2, rfl, ?_⟩
    rw [← hεf]
    have hr : algebraMap ℚ L (r : ℚ) ≠ 0 := by simp
    simp only [ε, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe,
      RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp

  have hB : ∀ x y f, x ∈ (B1 : Set (AfE ℚ L)ˣ) → y ∈ (B1 : Set (AfE ℚ L)ˣ) → x ∈ simTA L c → y ∈ simTA L c →
      lab x f → lab y f → y⁻¹ * x ∈ B2 := by
    rintro x y f - - - - ⟨a, k, r, η, hk, hη1, hη2, rfl, ha⟩ ⟨a', k', r', η', hk', hη1', hη2', rfl, ha'⟩
    have hf : f ≠ 0 := by
      rintro rfl
      rw [zero_mul, mul_zero] at ha
      exact mul_ne_zero a.ne_zero ((map_ne_zero c).2 a.ne_zero) ha
    let b : Lˣ := a * a'⁻¹ * η' * η⁻¹
    have hb : b ∈ simT ℚ c := by
      refine ⟨r * r'⁻¹, ?_⟩
      have hη0 : (η : L) * c η ≠ 0 := mul_ne_zero η.ne_zero ((map_ne_zero c).2 η.ne_zero)
      have hη0' : (η' : L) * c η' ≠ 0 := mul_ne_zero η'.ne_zero ((map_ne_zero c).2 η'.ne_zero)
      have hr' : algebraMap ℚ L (r' : ℚ) ≠ 0 := by simp
      have e : (b : L) * c b = ((a : L) * c a) * ((a' : L) * c a')⁻¹ * ((η' : L) * c η') * ((η : L) * c η)⁻¹ := by
        simp only [b, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
        ring
      rw [e, ha, ha']
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      field_simp
    have hab : a = b * (η * η'⁻¹) * a' := by
      apply Units.ext
      simp only [b, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    have hint : ratId ℚ L (η * η'⁻¹) ∈ intU ℚ L := by
      rw [GlobalTheory.T.principal_idele_integral_iff_unit]
      constructor
      · simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hη2' ⊢
        exact hη1.mul hη2'
      · simp only [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hη2 ⊢
        exact hη1'.mul hη2
    have e2 : (ratId ℚ L a' * k')⁻¹ * (ratId ℚ L a * k) = ratId ℚ L b * (ratId ℚ L (η * η'⁻¹) * (k'⁻¹ * k)) := by
      rw [hab, map_mul, map_mul]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [e2]
    exact mul_mem (Subgroup.mem_sup_left ⟨b, hb, rfl⟩)
      (Subgroup.mem_sup_right (mul_mem hint (mul_mem (inv_mem hk') hk)))
  obtain ⟨S₂, hS₂T, hS₂⟩ := cover_of_label S₆ (simTA L c) B2 (B1 : Set (AfE ℚ L)ˣ) lab hlab hB

  obtain ⟨S₄, hS₄⟩ := GlobalTheory.T.integral_units_finite_cosets L N hN
  obtain ⟨S₅, hS₅T, hS₅⟩ := cover_of_label S₄ (simTA L c) (congN ℚ L N) (intU ℚ L : Set (AfE ℚ L)ˣ)
    (fun k s => s⁻¹ * k ∈ congN ℚ L N) (fun k hk _ => hS₄ k hk)
    (fun x y s _ _ _ _ hx hy => by
      have e : y⁻¹ * x = (s⁻¹ * y)⁻¹ * (s⁻¹ * x) := by group
      rw [e]
      exact mul_mem (inv_mem hy) hx)

  let rep : (S₁ × S₂ × S₅) → DoubleCoset.Quotient (ratT L c : Set (simTA L c)) (U : Set (simTA L c)) :=
    fun p => DoubleCoset.mk (ratT L c) U ⟨p.1.1 * p.2.1.1 * p.2.2.1,
      mul_mem (mul_mem (hS₁T _ p.1.2) (hS₂T _ p.2.1.2)) (hS₅T _ p.2.2.2)⟩
  refine Finite.of_surjective rep ?_
  intro q
  induction q using Quotient.inductionOn' with
  | h x =>
  obtain ⟨x, hxT⟩ := x
  obtain ⟨s₁, hs₁, hy1, hyT⟩ := hS₁ x (Set.mem_univ _) hxT
  obtain ⟨s₂, hs₂, hz2, hzT⟩ := hS₂ _ hy1 hyT
  obtain ⟨γ, ⟨b, hb, rfl⟩, k, hk, hγk⟩ := Subgroup.mem_sup.1 hz2
  have hγT : ratId ℚ L b ∈ simTA L c := ratId_mem_simTA L c hb
  have hkT : k ∈ simTA L c := by
    have e : k = (ratId ℚ L b)⁻¹ * (s₂⁻¹ * (s₁⁻¹ * x)) := by rw [← hγk, inv_mul_cancel_left]
    rw [e]
    exact mul_mem (inv_mem hγT) hzT
  obtain ⟨s₅, hs₅, hw, hwT⟩ := hS₅ k hk hkT
  refine ⟨(⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ⟨s₅, hs₅⟩), ?_⟩
  show DoubleCoset.mk (ratT L c) U _ = DoubleCoset.mk (ratT L c) U _
  rw [DoubleCoset.eq]
  refine ⟨⟨ratId ℚ L b, hγT⟩, (Subgroup.mem_subgroupOf).2 ⟨b, hb, rfl⟩, ⟨s₅⁻¹ * k, hwT⟩, hcongU _ hwT hw, ?_⟩
  apply Subtype.ext
  have hx : x = s₁ * (s₂ * (ratId ℚ L b * k)) := by
    rw [hγk]
    group
  simp only [Subgroup.coe_mul]
  rw [hx]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.LKTorus
