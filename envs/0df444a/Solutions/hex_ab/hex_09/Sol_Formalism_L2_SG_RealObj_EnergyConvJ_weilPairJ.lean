-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.weilPairJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:48:24.761473+00:00
-- url     : https://prove2.me/submissions/30cf6ec5-ca18-4b20-bd9f-a7150154b1c8

import Mathlib
import Definitions.hex_fa.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralThreeComap
import Definitions.hex_c8.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_WeilPairJ
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_7a.hex_0c.Thm_Formalism_FourierDecayAlt_P_quadratic_convergence
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_bc.hex_10.Thm_Formalism_L2_SG_Pf_Choice_haar_tr
import Theorems.hex_9e.hex_a0.Thm_Formalism_L2_SG_Pf_Choice_isHaarOn_muS_gen
import Theorems.hex_a8.hex_6e.Thm_Formalism_L2_SG_Pf_Choice_kapN_ne_top
import Theorems.hex_28.hex_bf.Thm_Formalism_L2_SG_Pf_Choice_kapN_ne_zero
import Theorems.hex_d2.hex_34.Thm_Formalism_L2_SG_Pf_Choice_y_exists
import Theorems.hex_51.hex_63.Thm_Formalism_L2_SG_Pf_cfS_ne
import Theorems.hex_55.hex_6b.Thm_Formalism_L2_SG_Pf_choiceExists
import Theorems.hex_92.hex_a9.Thm_Formalism_L2_SG_Pf_muT_ne
import Theorems.hex_16.hex_8d.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_Tm_emb
import Theorems.hex_c6.hex_4b.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_Tm_inv
import Theorems.hex_7b.hex_a3.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_Tm_mem
import Theorems.hex_f0.hex_63.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_Tm_mul
import Theorems.hex_3d.hex_3d.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_inv_comap
import Theorems.hex_c4.hex_ee.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_lintegral_four_comap
import Theorems.hex_2d.hex_50.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_lintegral_three_comap
import Theorems.hex_64.hex_06.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_mem_om_loc
import Theorems.hex_5c.hex_13.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_mem_range_Tm
import Theorems.hex_8f.hex_4c.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_muS_inv
import Theorems.hex_ae.hex_3a.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_quot_conc
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sFinite_comap
import Theorems.hex_85.hex_fa.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sideC_SF
import Theorems.hex_5d.hex_b3.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sigC_Tm
import Theorems.hex_84.hex_81.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sigmaFinite_comap
import Theorems.hex_3d.hex_a8.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sloc_of_sset
import Theorems.hex_44.hex_79.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sset_of_sloc
import Theorems.hex_44.hex_09.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_weil_J
import Theorems.hex_bc.hex_46.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_dd_sub
import Theorems.hex_f4.hex_bb.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_inUJ_tr
import Theorems.hex_74.hex_5a.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_piC_eq
import Theorems.hex_53.hex_50.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_scale_eq
import Theorems.hex_83.hex_ef.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_sigC_eq
import Theorems.hex_86.hex_3b.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_sigC_mul
import Theorems.hex_44.hex_e8.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_sigC_norm
import Theorems.hex_b6.hex_0b.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_zc_eq
import Theorems.hex_08.hex_e6.Thm_Formalism_L2_SG_RealObj_EnergyIntQ_locDDQ
import Theorems.hex_b6.hex_91.Thm_Formalism_L2_SG_RealObj_EnergyIntTor_be_tor
import Theorems.hex_cd.hex_7f.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_uMat_ujOf
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_d2.hex_03.Thm_Formalism_MainNotions_BesselShellMomentBounds_quot_conc
import Theorems.hex_8d.hex_bd.Thm_Formalism_MainNotions_BridgeCSB_continuous_lmulM
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_30.hex_9e.Thm_Formalism_MainNotions_S_Inh_mul_mem_UH_Hpk_nonempty_parameter_models
import Theorems.hex_3c.hex_30.Thm_Formalism_MainNotions_S_Inh_obj_cayleyU_rows
import Theorems.hex_10.hex_32.Thm_Formalism_MainNotions_S_Inh_unitary_group_inv_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_62.Thm_Formalism_REAL_indefinite_unitary_unimodular
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958
import Theorems.hex_b2.hex_c9.Thm_P2M_Formalism_L2_SG_RealObj_EnergyIntLoc_transpC__ec58e5e52c54
import Theorems.hex_85.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__lbHaarUp_proved_9710c5be9b7a
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_7c.hex_d3.Thm_PI_UnitaryGroupMassFormula_LCG_DIdx_step
import Theorems.hex_ef.hex_b3.Thm_PI_WAU_B_step
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_20.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_continuous_lmulM
import Theorems.hex_e3.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_sigmaFinite_comap
import Theorems.hex_2c.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_key
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.L2.SG.RealObj.EnergyIntOm Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7}
variable [Fact Formalism.FourierDecayAlt.ThreeDimData.DecLow]
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hRT : ReproTr) (hL2 : L2RightTranslation) (hGp : GapOfHyp)
    (hLF : ∀ (D : D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (θ : ℝ) (C : Choice X θ), LocFactor C)
    (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) (X : HidaSetting D) (τ : D.what₂.Tau) :
    ∃ (μS ν : D.what₂.Word → Measure (Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))),
      (∀ u, SFinite (μS u) ∧ SFinite (ν u) ∧
        (∀ f : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) → ℝ≥0∞, Measurable f →
          ∫⁻ x, f x ∂(Formalism.REAL.muG (X.B.I.ε (vOf X τ))) = ∫⁻ x, ∫⁻ s, f (s * x) ∂(μS u) ∂(ν u)) ∧
        (μS u).map (fun x => x⁻¹) = μS u ∧ μS u (Formalism.L2.SG.Pf.WuDec.Sloc X u (vOf X τ))ᶜ = 0 ∧
        ∫⁻ z, ∫⁻ z', ∫⁻ s, ‖⟪X.B.σ (vOf X τ) (uMat z) (X.B.w (vOf X τ)),
            X.B.σ (vOf X τ) (uMat s) (X.B.σ (vOf X τ) (uMat z') (X.B.w (vOf X τ)))⟫_ℂ‖ₑ *
          ‖X.Wloc u (vOf X τ) z‖ₑ * ‖X.Wloc u (vOf X τ) z'‖ₑ ∂(μS u) ∂(ν u) ∂(ν u) < ⊤ ∧
        (∀ s ∈ Formalism.L2.SG.Pf.WuDec.Sloc X u (vOf X τ), (μS u).map (fun x => s * x) = μS u) ∧ μS u ≠ 0) ∧
      ∀ (u u' : D.what₂.Word) (sc : ℝ), 0 < sc → ∀ cv ∈ Formalism.L2.SG.RealObj.EnergyCut.GoodV (D := D) u u',
        ∀ g : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)),
          Zhat (X.B.I.ε (vOf X τ)) (frm X u sc (vOf X τ)) (frm X u' sc (vOf X τ)) (uMat g) = Matrix.diagonal cv →
          ∫⁻ z, ∫⁻ z', ∫⁻ s, ∫⁻ s', ‖⟪X.B.σ (vOf X τ) (uMat z) (X.B.w (vOf X τ)),
              X.B.σ (vOf X τ) (uMat (s * g * s'⁻¹)) (X.B.σ (vOf X τ) (uMat z') (X.B.w (vOf X τ)))⟫_ℂ‖ₑ *
            ‖X.Wloc u (vOf X τ) z‖ₑ * ‖X.Wloc u' (vOf X τ) z'‖ₑ ∂(μS u') ∂(μS u) ∂(ν u') ∂(ν u) < ⊤ := by
  rcases isEmpty_or_nonempty D.what₂.Word with hEW | hNW
  · exact ⟨fun _ => 0, fun _ => 0, fun u => isEmptyElim u, fun u => isEmptyElim u⟩
  obtain ⟨C⟩ := Formalism.L2.SG.Pf.choiceExists X 1 one_pos
  have h1 := (transpC' C τ).1
  have h2 := (transpC' C τ).2.1
  have hg := (transpC' C τ).2.2.1
  obtain ⟨P, hP⟩ := Formalism.MainNotions.S.Inh.obj_cayleyU_rows D
  obtain ⟨yc, hyc, hycl⟩ := y_exists (n_eq' X) (X.B.I.ε (vOf X τ)) (epsSH D.R)
    (fun i => by rw [X.eps_eq]; exact congrArg (epsS D.R) (Fin.ext rfl))
    (X.B.lam (vOf X τ)) (lamD D τ)
    (fun i => by
      rw [X.lam_eq, show X.pl (vOf X τ) = τ from X.pl.apply_symm_apply τ]
      exact congrArg (lamS D.R (D.hc τ)) (Fin.ext rfl))
    (X.B.σ (vOf X τ)) (X.ds (vOf X τ)).2.2.1 (X.low (vOf X τ)).2 (Qcs C τ) (Qics C τ) h2 hg P hP
  set σc := sigB X (Qcs C τ) (Qics C τ) τ with hσc
  set w0 := σc yc (X.B.w (vOf X τ)) with hw0
  have hlow : IsLowUnitH D.R.k D.R.rS (epsSH D.R) (lamD D τ) σc w0 := by
    refine ⟨P, hP, ?_, hycl⟩
    rw [hw0, sigC_norm C τ hyc]
    exact (X.low (vOf X τ)).1
  obtain ⟨h, hgap, hok⟩ := hGp D hG τ
  set μNc := (muNB D 1).map (conjE (Formalism.L2.SG.Pf.muT_ne D)) with hμNc
  have hμN : Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Nset D.R.k D.R.rS) μNc := muNc_haar one_pos
  have sN : SigmaFinite (muNB D 1) :=
    (Formalism.MainNotions.BridgeCSB.haarLieN _ _ _ (kapN_ne_zero D one_pos) (kapN_ne_top D 1)).1

  have hdat : ∀ u : D.what₂.Word, ∃ (l : X.B.H (vOf X τ) → X.Vloc u (vOf X τ)) (a : ℂ) (νq : Measure (Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)),
      SFinite νq ∧
      Formalism.FourierDecayAlt.ThreeDimData.Side D.R.k D.R.rS (epsSH D.R) (lamD D τ) h σc w0 (zB X (C.Qi τ) u τ) Formalism.QuantumDeterminants.cStd
        (fun i => ((D.hcW u τ).u i : ℝ)) (piB X (Qcs C τ) (Qics C τ) u τ) (C.muW u τ) μNc
        (muGB X (Qcs C τ) (Qics C τ) τ) νq ∧
      (∀ x ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp σc w0, ∀ y ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp σc w0,
        Formalism.FourierDecayAlt.ThreeDimData.be (zB X (C.Qi τ) u τ) Formalism.QuantumDeterminants.cStd (piB X (Qcs C τ) (Qics C τ) u τ) σc (C.muW u τ) μNc x y =
          (innerSL ℂ (l y)).smulRight (l x)) ∧
      ∀ γ, X.Wloc u (vOf X τ) γ = a • l (X.B.σ (vOf X τ) (uMat γ) (X.B.w (vOf X τ))) := by
    intro u
    obtain ⟨l, a, hbe, hW⟩ := Formalism.L2.SG.RealObj.EnergyIntQ.locDDQ hI hRT hL2 hGp hG C (hLF D hG X 1 C) u τ
    obtain ⟨νq, hsf, hS⟩ := sideC_SF C one_pos u τ hgap hok hlow
    have hμW := C.muW_haar u τ
    have : SigmaFinite (C.muW u τ) := hμW.1
    refine ⟨l, a, νq, hsf, hS, fun x hx y hy => ?_, hW⟩
    rw [← scale_eq D, be_tor (Formalism.L2.SG.Pf.muT_ne D) (zT C u τ).1 (cS D) (piB X (C.Q τ) (C.Qi τ) u τ)
      (piB X (Qcs C τ) (Qics C τ) u τ) (sigB X (C.Q τ) (C.Qi τ) τ) σc (sigC_eq C τ)
      (fun _ hh => piC_eq C u τ hh) (C.muW u τ) (muNB D 1) hμW.2.2.1 x y]
    exact hbe x (dd_sub C τ hyc hx) y (dd_sub C τ hyc hy)
  choose l a νq hsf hS hl hW using hdat

  obtain ⟨hyiU, hyi⟩ := Formalism.MainNotions.S.Inh.unitary_group_inv_mem yc hyc
  set yi := Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS * ycᴴ * Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS with hyidef
  have hyi' : yc * yi = 1 := mul_eq_one_comm.mp hyi
  set yJ : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) :=
    Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.ujOf _ (inUJ_tr (transpC' C τ) hyiU) with hyJ
  have hTyJ : Matrix.of (Tm C τ yJ) = yi := by
    show Qics C τ * uMat yJ * Qcs C τ = yi
    rw [hyJ, Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.uMat_ujOf, show Qics C τ * (Qcs C τ * yi * Qics C τ) * Qcs C τ =
      (Qics C τ * Qcs C τ) * yi * (Qics C τ * Qcs C τ) by simp only [Matrix.mul_assoc], h1, Matrix.one_mul, Matrix.mul_one]
  have hTyJi : Matrix.of (Tm C τ yJ⁻¹) = yc := by
    rw [Tm_inv]
    show (Matrix.of (Tm C τ yJ))⁻¹ = yc
    rw [hTyJ]
    exact Matrix.inv_eq_right_inv hyi
  have key : ∀ x : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)), X.B.σ (vOf X τ) (uMat (x * yJ⁻¹)) (X.B.w (vOf X τ)) = σc (Matrix.of (Tm C τ x)) w0 := by
    intro x
    rw [← sigC_Tm C τ (x * yJ⁻¹), hw0, sigC_mul C τ (Tm_mem C τ x) hyc, Tm_mul]
    show σc (Matrix.of (Tm C τ x) * Matrix.of (Tm C τ yJ⁻¹)) (X.B.w (vOf X τ)) = _
    rw [hTyJi]
  have hWl : ∀ u (x : Formalism.REAL.UJ (X.B.I.ε (vOf X τ))), X.Wloc u (vOf X τ) (x * yJ⁻¹) = a u • l u (σc (Matrix.of (Tm C τ x)) w0) := by
    intro u x
    rw [hW u, key]
  have hsig : ∀ y : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)), X.B.σ (vOf X τ) (uMat y) = σc (Matrix.of (Tm C τ y)) := fun y =>
    (sigC_Tm C τ y).symm

  have hμGc := haar_tr (n_eq' X) (X.B.I.ε (vOf X τ)) (Qcs C τ) (Qics C τ) h2 hg
  have hSH : ∀ u, Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ))
      (Formalism.MainNotions.S.muS (C.muW u τ) μNc) := fun u =>
    isHaarOn_muS_gen (zT C u τ).1 (zT C u τ).2 (C.muW_haar u τ) (C.muW_one u τ)
      (Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.2 _ _ _ hμN)
  have hSc0 : ∀ u, Formalism.MainNotions.S.muS (C.muW u τ) μNc {m | Matrix.of m ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0 := by
    intro u
    refine measure_mono_null ?_ (hSH u).2.2.1
    intro m hm
    simp only [Set.mem_ofPred_eq] at hm ⊢
    intro hmS
    apply hm
    obtain ⟨h0, hh0, n0, hn0, he⟩ := hmS
    rw [he]
    exact Formalism.MainNotions.S.Inh.mul_mem_UH_Hpk_nonempty_parameter_models _ _ hh0.1 hn0.1
  have hνc0 : ∀ u, νq u {m | Matrix.of m ∉ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS)} = 0 := fun u =>
    quot_conc (hS u).2.2.2.2.2.2.2.2.2.2.2.2 hμGc.2.2.1 (hSc0 u) (hSH u).2.1
  have hcm : ∀ (c : ℝ≥0∞), c ≠ ⊤ → ∀ (μ : Measure (Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))) (f : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) → ℝ≥0∞),
      ∫⁻ x, c * f x ∂μ = c * ∫⁻ x, f x ∂μ := fun c hc μ f => lintegral_const_mul' c f hc
  refine ⟨fun u => (Formalism.MainNotions.S.muS (C.muW u τ) μNc).comap (Tm C τ),
    fun u => ((νq u).comap (Tm C τ)).map (MeasurableEquiv.mulRight yJ⁻¹), fun u => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := (hSH u).1
    have := sigmaFinite_comap C τ (hSc0 u)
    infer_instance
  · have := hsf u
    have := sFinite_comap C τ (μ := νq u)
    infer_instance
  · intro f hf
    have hf' : Measurable (fun y : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) => f (y * yJ⁻¹)) := hf.comp (measurable_mul_const _)
    have hq : Formalism.MainNotions.S.IsQuotMeas (muGB X (Qcs C τ) (Qics C τ) τ) (Formalism.MainNotions.S.muS (C.muW u τ) μNc) (νq u) :=
      (hS u).2.2.2.2.2.2.2.2.2.2.2.2
    rw [lintegral_map_equiv]
    calc ∫⁻ x, f x ∂(Formalism.REAL.muG (X.B.I.ε (vOf X τ)))
        = ∫⁻ x, f (x * yJ⁻¹) ∂(Formalism.REAL.muG (X.B.I.ε (vOf X τ))) := by
          rw [← lintegral_map hf (measurable_mul_const yJ⁻¹), Formalism.REAL.indefinite_unitary_unimodular _ _ yJ⁻¹]
      _ = _ := weil_J C τ hq (hSc0 u) (hνc0 u) _ hf'
      _ = _ := by
          refine lintegral_congr fun x => lintegral_congr fun s => ?_
          simp only [MeasurableEquiv.coe_mulRight, mul_assoc]
  · exact inv_comap C τ (hSc0 u) (muS_inv (zT C u τ).1 (zT C u τ).2
      (Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.1 _ _ _ _ (zT C u τ).1 (zT C u τ).2 (C.muW_haar u τ))
      (Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.2 _ _ _ hμN))
  · rw [(Tm_emb C τ).comap_apply]
    refine measure_mono_null ?_ (hSH u).2.2.1
    rintro _ ⟨x, hx, rfl⟩ hxs
    exact hx (sloc_of_sset C τ u x hxs)
  ·
    have hint := (Formalism.FourierDecayAlt.P.quadratic_convergence hI D.R.k D.R.rS _ _ (Dc C one_pos u u τ) (epsSH D.R) (lamD D τ) h _
      σc w0 _ _ (νq u) (νq u) (hS u) (hS u) (l u) (l u) (hl u) (hl u)).2
    have e : ∀ x x' s : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)),
        ‖⟪X.B.σ (vOf X τ) (uMat (x * yJ⁻¹)) (X.B.w (vOf X τ)), X.B.σ (vOf X τ) (uMat s) (X.B.σ (vOf X τ) (uMat (x' * yJ⁻¹)) (X.B.w (vOf X τ)))⟫_ℂ‖ₑ *
          ‖X.Wloc u (vOf X τ) (x * yJ⁻¹)‖ₑ * ‖X.Wloc u (vOf X τ) (x' * yJ⁻¹)‖ₑ =
        (‖a u‖ₑ * ‖a u‖ₑ) * (((‖⟪σc (Matrix.of (Tm C τ x)) w0, σc (Matrix.of (Tm C τ s))
          (σc (Matrix.of (Tm C τ x')) w0)⟫_ℂ‖₊ : NNReal) : ℝ≥0∞) * ((‖l u (σc (Matrix.of (Tm C τ x)) w0)‖₊ : NNReal) : ℝ≥0∞) *
          ((‖l u (σc (Matrix.of (Tm C τ x')) w0)‖₊ : NNReal) : ℝ≥0∞)) := by
      intro x x' s
      rw [key, key, hsig s, hWl, hWl, enorm_smul, enorm_smul]
      show _ * (‖a u‖ₑ * ‖l u (σc (Matrix.of (Tm C τ x)) w0)‖ₑ) * (‖a u‖ₑ * ‖l u (σc (Matrix.of (Tm C τ x')) w0)‖ₑ) = _
      simp only [enorm]
      ring
    have step : ∫⁻ z, ∫⁻ z', ∫⁻ s, ‖⟪X.B.σ (vOf X τ) (uMat z) (X.B.w (vOf X τ)), X.B.σ (vOf X τ) (uMat s)
        (X.B.σ (vOf X τ) (uMat z') (X.B.w (vOf X τ)))⟫_ℂ‖ₑ * ‖X.Wloc u (vOf X τ) z‖ₑ * ‖X.Wloc u (vOf X τ) z'‖ₑ
          ∂((Formalism.MainNotions.S.muS (C.muW u τ) μNc).comap (Tm C τ))
          ∂(((νq u).comap (Tm C τ)).map (MeasurableEquiv.mulRight yJ⁻¹))
          ∂(((νq u).comap (Tm C τ)).map (MeasurableEquiv.mulRight yJ⁻¹)) =
        (‖a u‖ₑ * ‖a u‖ₑ) * ∫⁻ x, ∫⁻ x', ∫⁻ s, (((‖⟪σc (Matrix.of (Tm C τ x)) w0, σc (Matrix.of (Tm C τ s))
          (σc (Matrix.of (Tm C τ x')) w0)⟫_ℂ‖₊ : NNReal) : ℝ≥0∞) * ((‖l u (σc (Matrix.of (Tm C τ x)) w0)‖₊ : NNReal) : ℝ≥0∞) *
          ((‖l u (σc (Matrix.of (Tm C τ x')) w0)‖₊ : NNReal) : ℝ≥0∞))
          ∂((Formalism.MainNotions.S.muS (C.muW u τ) μNc).comap (Tm C τ)) ∂((νq u).comap (Tm C τ)) ∂((νq u).comap (Tm C τ)) := by
      rw [lintegral_map_equiv, ← hcm _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      refine lintegral_congr fun x => ?_
      rw [lintegral_map_equiv, ← hcm _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      refine lintegral_congr fun x' => ?_
      rw [← hcm _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      refine lintegral_congr fun s => ?_
      exact e x x' s
    rw [step]
    have hL := lintegral_three_comap C τ (hνc0 u) (hSc0 u) (fun m m' p => ((‖⟪σc (Matrix.of m) w0, σc (Matrix.of p)
          (σc (Matrix.of m') w0)⟫_ℂ‖₊ : NNReal) : ℝ≥0∞) * ((‖l u (σc (Matrix.of m) w0)‖₊ : NNReal) : ℝ≥0∞) *
          ((‖l u (σc (Matrix.of m') w0)‖₊ : NNReal) : ℝ≥0∞))
    beta_reduce at hL
    rw [hL]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top) hint
  · intro s hs
    have hmap : ((Formalism.MainNotions.S.muS (C.muW u τ) μNc).comap (Tm C τ)).map (Tm C τ) = Formalism.MainNotions.S.muS (C.muW u τ) μNc := by
      rw [(Tm_emb C τ).map_comap, Measure.restrict_eq_self_of_ae_mem]
      rw [ae_iff]
      refine measure_mono_null (fun m hm => ?_) (hSc0 u)
      simp only [Set.mem_ofPred_eq] at hm ⊢
      exact fun h => hm (mem_range_Tm C τ h)
    have hTs := sset_of_sloc C τ u s hs
    have hleft := (hSH u).2.2.2 _ hTs
    have hlm : Measurable (Formalism.QuantumDeterminants.lmulM (k := D.R.k) (r := D.R.rS) (Matrix.of (Tm C τ s))) :=
      (Formalism.MainNotions.BridgeCSB.continuous_lmulM _).measurable
    have hcomm : Tm C τ ∘ (fun x => s * x) = Formalism.QuantumDeterminants.lmulM (Matrix.of (Tm C τ s)) ∘ Tm C τ := by
      funext y
      exact Tm_mul C τ s y
    rw [← (Tm_emb C τ).comap_map (((Formalism.MainNotions.S.muS (C.muW u τ) μNc).comap (Tm C τ)).map (fun x => s * x)),
      Measure.map_map (Tm_emb C τ).measurable (measurable_const_mul s), hcomm,
      ← Measure.map_map hlm (Tm_emb C τ).measurable, hmap, hleft]
  · intro h0
    beta_reduce at h0
    have hmap : ((Formalism.MainNotions.S.muS (C.muW u τ) μNc).comap (Tm C τ)).map (Tm C τ) = Formalism.MainNotions.S.muS (C.muW u τ) μNc := by
      rw [(Tm_emb C τ).map_comap, Measure.restrict_eq_self_of_ae_mem]
      rw [ae_iff]
      refine measure_mono_null (fun m hm => ?_) (hSc0 u)
      simp only [Set.mem_ofPred_eq] at hm ⊢
      exact fun h => hm (mem_range_Tm C τ h)
    apply (hSH u).2.1
    rw [← hmap, h0, Measure.map_zero]
  ·
    intro u u' sc hsc cv hcv g hgd
    have hom := mem_om_loc (Formalism.L2.SG.Pf.cfS_ne D) (transpC' C τ) hsc u u' cv hcv g hgd
    rw [zc_eq, zc_eq] at hom
    set γc := Formalism.L2.SG.RealObj.trG (Qcs C τ) (Qics C τ) g with hγc
    have hint := (Formalism.FourierDecayAlt.P.quadratic_convergence hI D.R.k D.R.rS _ _ (Dc C one_pos u u' τ) (epsSH D.R) (lamD D τ) h _
      σc w0 _ _ (νq u) (νq u') (hS u) (hS u') (l u) (l u') (hl u) (hl u')).1 γc hom
    have hsg : ∀ s s' : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)),
        X.B.σ (vOf X τ) (uMat (s * g * s'⁻¹)) = σc (Matrix.of (Tm C τ s) * γc * (Matrix.of (Tm C τ s'))⁻¹) := by
      intro s s'
      rw [hsig, Tm_mul, Tm_mul, Tm_inv]
      rfl
    have e : ∀ x x' s s' : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)),
        ‖⟪X.B.σ (vOf X τ) (uMat (x * yJ⁻¹)) (X.B.w (vOf X τ)), X.B.σ (vOf X τ) (uMat (s * g * s'⁻¹))
          (X.B.σ (vOf X τ) (uMat (x' * yJ⁻¹)) (X.B.w (vOf X τ)))⟫_ℂ‖ₑ * ‖X.Wloc u (vOf X τ) (x * yJ⁻¹)‖ₑ * ‖X.Wloc u' (vOf X τ) (x' * yJ⁻¹)‖ₑ =
        (‖a u‖ₑ * ‖a u'‖ₑ) * (((‖⟪σc (Matrix.of (Tm C τ x)) w0,
          σc (Matrix.of (Tm C τ s) * γc * (Matrix.of (Tm C τ s'))⁻¹) (σc (Matrix.of (Tm C τ x')) w0)⟫_ℂ‖₊ : NNReal) : ℝ≥0∞) *
          ((‖l u (σc (Matrix.of (Tm C τ x)) w0)‖₊ : NNReal) : ℝ≥0∞) *
          ((‖l u' (σc (Matrix.of (Tm C τ x')) w0)‖₊ : NNReal) : ℝ≥0∞)) := by
      intro x x' s s'
      rw [key, key, hsg, hWl, hWl, enorm_smul, enorm_smul]
      show _ * (‖a u‖ₑ * ‖l u (σc (Matrix.of (Tm C τ x)) w0)‖ₑ) * (‖a u'‖ₑ * ‖l u' (σc (Matrix.of (Tm C τ x')) w0)‖ₑ) = _
      simp only [enorm]
      ring
    have step : ∫⁻ z, ∫⁻ z', ∫⁻ s, ∫⁻ s', ‖⟪X.B.σ (vOf X τ) (uMat z) (X.B.w (vOf X τ)),
        X.B.σ (vOf X τ) (uMat (s * g * s'⁻¹)) (X.B.σ (vOf X τ) (uMat z') (X.B.w (vOf X τ)))⟫_ℂ‖ₑ *
          ‖X.Wloc u (vOf X τ) z‖ₑ * ‖X.Wloc u' (vOf X τ) z'‖ₑ
          ∂((Formalism.MainNotions.S.muS (C.muW u' τ) μNc).comap (Tm C τ)) ∂((Formalism.MainNotions.S.muS (C.muW u τ) μNc).comap (Tm C τ))
          ∂(((νq u').comap (Tm C τ)).map (MeasurableEquiv.mulRight yJ⁻¹))
          ∂(((νq u).comap (Tm C τ)).map (MeasurableEquiv.mulRight yJ⁻¹)) =
        (‖a u‖ₑ * ‖a u'‖ₑ) * ∫⁻ x, ∫⁻ x', ∫⁻ s, ∫⁻ s', (((‖⟪σc (Matrix.of (Tm C τ x)) w0,
          σc (Matrix.of (Tm C τ s) * γc * (Matrix.of (Tm C τ s'))⁻¹) (σc (Matrix.of (Tm C τ x')) w0)⟫_ℂ‖₊ : NNReal) : ℝ≥0∞) *
          ((‖l u (σc (Matrix.of (Tm C τ x)) w0)‖₊ : NNReal) : ℝ≥0∞) *
          ((‖l u' (σc (Matrix.of (Tm C τ x')) w0)‖₊ : NNReal) : ℝ≥0∞))
          ∂((Formalism.MainNotions.S.muS (C.muW u' τ) μNc).comap (Tm C τ)) ∂((Formalism.MainNotions.S.muS (C.muW u τ) μNc).comap (Tm C τ))
          ∂((νq u').comap (Tm C τ)) ∂((νq u).comap (Tm C τ)) := by
      rw [lintegral_map_equiv, ← hcm _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      refine lintegral_congr fun x => ?_
      rw [lintegral_map_equiv, ← hcm _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      refine lintegral_congr fun x' => ?_
      rw [← hcm _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      refine lintegral_congr fun s => ?_
      rw [← hcm _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)]
      refine lintegral_congr fun s' => ?_
      exact e x x' s s'
    rw [step]
    have hL := lintegral_four_comap C τ (hνc0 u) (hνc0 u') (hSc0 u) (hSc0 u') (fun m m' p p' => ((‖⟪σc (Matrix.of m) w0,
          σc (Matrix.of p * γc * (Matrix.of p')⁻¹) (σc (Matrix.of m') w0)⟫_ℂ‖₊ : NNReal) : ℝ≥0∞) *
          ((‖l u (σc (Matrix.of m) w0)‖₊ : NNReal) : ℝ≥0∞) * ((‖l u' (σc (Matrix.of m') w0)‖₊ : NNReal) : ℝ≥0∞))
    beta_reduce at hL
    rw [hL]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top) hint
end Formalism.L2.SG.RealObj.EnergyConvJ
