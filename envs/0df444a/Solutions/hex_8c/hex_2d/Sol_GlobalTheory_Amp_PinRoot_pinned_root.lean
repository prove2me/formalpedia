-- Prove2me | solution 1 for GlobalTheory.Amp.PinRoot.pinned_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:51:18.321635+00:00
-- url     : https://prove2.me/submissions/0df9ac40-97f6-4fe3-ae37-c19af6db9e5e

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_c5.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_HaarMeasureUniqueness
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisedMeasureEqProdBesselRootMeasures
import Theorems.hex_4d.hex_eb.Thm_GlobalTheory_Amp_PinRoot_sinf_nh
import Theorems.hex_eb.hex_b4.Thm_GlobalTheory_Amp_PinRoot_haar_conj
import Theorems.hex_81.hex_57.Thm_GlobalTheory_Amp_PinRoot_pin_pi
import Theorems.hex_bd.hex_03.Thm_GlobalTheory_Amp_PinRoot_root_base
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_Amp_PinRoot_conj_loc
import Theorems.hex_51.hex_4d.Thm_GlobalTheory_Amp_PinRoot_sinf_conj_iff
import Theorems.hex_77.hex_10.Thm_GlobalTheory_Amp_PinRoot_trG_mul
import Theorems.hex_90.hex_58.Thm_GlobalTheory_Amp_PinRoot_trG_inv
import Theorems.hex_73.hex_7a.Thm_GlobalTheory_Amp_PinRoot_cMr_trG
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
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
import Theorems.hex_1a.hex_a0.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_inv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_16.hex_66.Thm_Formalism_L2_SG_Pf_LocF_local_dictionary_all
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_30.hex_45.Thm_Formalism_L2_SG_RealConjugatorData_cMr_measEmb
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_99.hex_de.Thm_Formalism_MainNotions_BridgeCSchur_SqRep_inv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_dc.hex_89.Thm_GlobalTheory_Amp_RootMove_rootMeas_move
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_e6.hex_46.Thm_PI_ScPiBuildW_Rv_locFrame_e
import Theorems.hex_1a.hex_0b.Thm_PI_ScPiBuildW_Rv_locFrame_f
import Theorems.hex_ce.hex_54.Thm_PI_ScPiBuildW_Rv_locFrame_w
import Theorems.hex_62.hex_93.Thm_PI_ScPiBuildW_Rv_locFrame_z
import Theorems.hex_7f.hex_f4.Thm_PI_UnitaryGroupMassFormula_BesselLevi_inv_apply
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
import Theorems.hex_33.hex_13.Thm_PI_VolSemiDirect_W_Cj_trG_inv
import Theorems.hex_e3.hex_0c.Thm_PI_VolSemiDirect_W_Cj_trG_mul
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_44.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_pt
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
import Theorems.hex_f5.hex_83.Thm_WlocSk_HM_haar_conj
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_e
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_f
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_w
attribute [local simp] PI.ScPiBuildW.Rv.locFrame_z
attribute [local simp] PI.UnitaryGroupMassFormula.MeasWCore.Memb.mapV_apply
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
attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww


section
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Loc
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Loc
end GlobalTheory.Amp.PinRoot
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Gen
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
end Gen
section Loc
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Loc
end GlobalTheory.Amp.PinRoot
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Glob
variable {D : D7} (X : HidaSetting D)
end Glob
end GlobalTheory.Amp.PinRoot
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Base
variable {D : D7} (X : HidaSetting D)
end Base
end GlobalTheory.Amp.PinRoot
noncomputable section
namespace GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
section Main
variable {D : D7} (X : HidaSetting D)
variable {θ : ℝ} (C : Choice X θ) (τ : D.what₂.Tau)
private lemma trG_mem_UH {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (τ : D.what₂.Tau)
    (γ : Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) :
    trG (C.Q τ) (C.Qi τ) γ ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS) := by
  have hQ : C.Q τ * C.Qi τ = 1 := (C.isT τ).2.1
  have hH : (C.Q τ)ᴴ * Formalism.REAL.Jm (X.B.I.ε (vOf X τ)) * C.Q τ = Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS := (C.isT τ).2.2.1
  have hU : (uMat γ)ᴴ * Formalism.REAL.Jm (X.B.I.ε (vOf X τ)) * uMat γ = Formalism.REAL.Jm (X.B.I.ε (vOf X τ)) := γ.2
  show (trG (C.Q τ) (C.Qi τ) γ)ᴴ * Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS * trG (C.Q τ) (C.Qi τ) γ = Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS
  rw [← hH]
  unfold trG
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (C.Q τ) (C.Qi τ), hQ, Matrix.one_mul,
    ← Matrix.mul_assoc (C.Qi τ)ᴴ (C.Q τ)ᴴ, ← Matrix.conjTranspose_mul, hQ, Matrix.conjTranspose_one, Matrix.one_mul,
    ← Matrix.mul_assoc (Formalism.REAL.Jm (X.B.I.ε (vOf X τ))) (uMat γ)]
  rw [← Matrix.mul_assoc (uMat γ)ᴴ (Formalism.REAL.Jm (X.B.I.ε (vOf X τ)) * uMat γ) (C.Q τ),
    ← Matrix.mul_assoc (uMat γ)ᴴ (Formalism.REAL.Jm (X.B.I.ε (vOf X τ))) (uMat γ), hU]
end Main
end GlobalTheory.Amp.PinRoot
end
end
end
end
end
end

set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
namespace GlobalTheory.Amp.PinRoot
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (θ : ℝ) (C : Choice X θ) (u u' : D.what₂.Word) (s : TT Y u u') (w : Point D.host.E (D.R.rS + 1)) (μR : Measure X.B.I.Ginf), Formalism.L2.SG.VolPin.IsPinnedR s w μR → ∃ μl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v)), μR = Measure.pi μl ∧ (∀ v, Formalism.L2.SG.RealObj.IsHaarLoc (Formalism.L2.SG.RealObj.StSet (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u))) (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u'))) (s.pt.1 v)) (μl v)) ∧ IsHaarOnSet X.B.I (Formalism.L2.SG.TermOp.Vanish.Rset s) μR ∧ ∀ τ, ∃ p, IsRootMeasR D (zB X (C.Qi τ) u τ) (zB X (C.Qi τ) u' τ) p (Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) (s.pt.1 (vOf X τ))) ((μl (vOf X τ)).map (fun y => Matrix.of.symm (Formalism.L2.SG.RealObj.trG (C.Q τ) (C.Qi τ) ((s.pt.1 (vOf X τ))⁻¹ * y * (s.pt.1 (vOf X τ)))))) := by
  intro D X Y θ C u u' s w μR h
  obtain ⟨γw, s0, s1, μw, hrep, hs0, hs1, hpt, hH, hm, hμR⟩ := h
  obtain ⟨m, hmH, hmmap, hμw⟩ := pin_pi X u u' w γw hrep μw hH hm
  haveI : ∀ v, SigmaFinite (m v) := fun v => (hmH v).1
  have hcjm : ∀ v, Measurable (fun y : Formalism.REAL.UJ (X.B.I.ε v) => s0 v * y * (s0 v)⁻¹) := fun v =>
    (measurable_const_mul (s0 v)).mul_const _
  have hST : ∀ v, ∀ z, s0 v * z * (s0 v)⁻¹ ∈
      StSet (InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u)))
        (InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u'))) (s.pt.1 v) ↔
      z ∈ Formalism.L2.SG.NGPin.StV X u u' γw v := by
    intro v z
    have e : (s.pt.1 v)⁻¹ * (s0 v * z * (s0 v)⁻¹) * s.pt.1 v = s1 v * ((γw v)⁻¹ * z * γw v) * (s1 v)⁻¹ := by
      rw [hpt]
      simp only [Pi.mul_apply, Pi.inv_apply]
      group
    show (s0 v * z * (s0 v)⁻¹ ∈ InfCut.JacobianCoordinates.NLoc _ _ _ ∧
      (s.pt.1 v)⁻¹ * (s0 v * z * (s0 v)⁻¹) * s.pt.1 v ∈ InfCut.JacobianCoordinates.NLoc _ _ _) ↔ _
    rw [e]
    exact and_congr (conj_loc X u hs0 v z) (conj_loc X u' hs1 v _)
  let μl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v)) := fun v => (m v).map (fun y => s0 v * y * (s0 v)⁻¹)
  have hμlH : ∀ v, IsHaarLoc
      (StSet (InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u)))
        (InfCut.JacobianCoordinates.NLoc (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u'))) (s.pt.1 v))
      (μl v) := fun v => haar_conj _ _ (s0 v) (hST v) (hmH v)
  refine ⟨μl, ?_, hμlH, ?_, ?_⟩
  · rw [hμR, hμw]
    haveI : ∀ v, SigmaFinite ((m v).map (fun y => s0 v * y * (s0 v)⁻¹)) := fun v => (hμlH v).1
    have e : (fun y : X.B.I.Ginf => s0 * y * s0⁻¹) = fun y v => (fun z => s0 v * z * (s0 v)⁻¹) (y v) := rfl
    rw [e, Measure.pi_map_pi (fun v => (hcjm v).aemeasurable)]
  · rw [hμR]
    refine haar_conj (StInf X u u' γw) (Formalism.L2.SG.TermOp.Vanish.Rset s) s0 ?_ hH
    intro z
    have e : (s.pt.1)⁻¹ * (s0 * z * s0⁻¹) * s.pt.1 = s1 * (γw⁻¹ * z * γw) * s1⁻¹ := by
      rw [hpt]
      group
    show (s0 * z * s0⁻¹ ∈ X.NinfU u ∧ (s.pt.1)⁻¹ * (s0 * z * s0⁻¹) * s.pt.1 ∈ X.NinfU u') ↔
      (z ∈ X.NinfU u ∧ γw⁻¹ * z * γw ∈ X.NinfU u')
    rw [e]
    exact and_congr (sinf_conj_iff X u hs0 z) (sinf_conj_iff X u' hs1 _)
  · intro τ
    refine ⟨Formalism.MainNotions.S.ThB.ptLoc D τ w, ?_⟩
    have hb := root_base X C u u' w γw τ hrep (m (vOf X τ)) (hmH _) (hmmap _)
    have hz := Formalism.L2.SG.Pf.zTr C u τ
    have hz' := Formalism.L2.SG.Pf.zTr C u' τ
    have hT : 0 < Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by
      rw [hz.2]
      exact Formalism.MainNotions.BridgeLemma.Tr_pos D u
    have hT' : 0 < Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u' τ) := by
      rw [hz'.2]
      exact Formalism.MainNotions.BridgeLemma.Tr_pos D u'
    have ha : trG (C.Q τ) (C.Qi τ) (s0 (vOf X τ)) ∈ Formalism.QuantumDeterminants.Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ) :=
      (Formalism.L2.SG.Pf.LocF.local_dictionary_all D X θ C u τ (s0 (vOf X τ))).2 (sinf_nh X u hs0 (vOf X τ))
    have ha' : trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ)) ∈ Formalism.QuantumDeterminants.Sset D.R.k D.R.rS (zB X (C.Qi τ) u' τ) :=
      (Formalism.L2.SG.Pf.LocF.local_dictionary_all D X θ C u' τ (s1 (vOf X τ))).2 (sinf_nh X u' hs1 (vOf X τ))
    have hmove := GlobalTheory.Amp.RootMove.rootMeas_move D _ _ _ _ _ _ _ hz.1 hz'.1 hT hT'
      (trG_mem_UH C τ (γw (vOf X τ))) ha ha' hb
    have hg : trG (C.Q τ) (C.Qi τ) (s.pt.1 (vOf X τ)) =
        trG (C.Q τ) (C.Qi τ) (s0 (vOf X τ)) * trG (C.Q τ) (C.Qi τ) (γw (vOf X τ)) *
          (trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ)))⁻¹ := by
      rw [hpt]
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [trG_mul X C τ, trG_mul X C τ, trG_inv X C τ]
    have hGm : Measurable (fun x : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS => fun i j => ((trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ))) * Matrix.of x * (trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ)))⁻¹) i j) := by
      apply Continuous.measurable
      fun_prop
    have hcm := (Formalism.L2.SG.RealConjugatorData.cMr_measEmb C γw τ).measurable
    have hFeq : (fun y : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) =>
        Matrix.of.symm (trG (C.Q τ) (C.Qi τ) ((s.pt.1 (vOf X τ))⁻¹ * y * s.pt.1 (vOf X τ)))) =
        (fun x : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS => fun i j => ((trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ))) * Matrix.of x * (trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ)))⁻¹) i j) ∘
          Formalism.L2.SG.RealConjugatorData.cMr C γw τ ∘ (fun y => (s0 (vOf X τ))⁻¹ * y * s0 (vOf X τ)) := by
      funext y
      simp only [Function.comp_apply]
      have e1 : (s.pt.1 (vOf X τ))⁻¹ * y * s.pt.1 (vOf X τ) = s1 (vOf X τ) * ((γw (vOf X τ))⁻¹ *
          ((s0 (vOf X τ))⁻¹ * y * s0 (vOf X τ)) * γw (vOf X τ)) * (s1 (vOf X τ))⁻¹ := by
        rw [hpt]
        simp only [Pi.mul_apply, Pi.inv_apply]
        group
      rw [e1, trG_mul X C τ, trG_mul X C τ, trG_inv X C τ, ← cMr_trG X C τ γw _]
      rfl
    have hF : Measurable (fun y : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) =>
        Matrix.of.symm (trG (C.Q τ) (C.Qi τ) ((s.pt.1 (vOf X τ))⁻¹ * y * s.pt.1 (vOf X τ)))) := by
      rw [hFeq]
      exact hGm.comp (hcm.comp ((measurable_const_mul _).mul_const _))
    have hμ : (μl (vOf X τ)).map (fun y =>
        Matrix.of.symm (trG (C.Q τ) (C.Qi τ) ((s.pt.1 (vOf X τ))⁻¹ * y * s.pt.1 (vOf X τ)))) =
        ((m (vOf X τ)).map (Formalism.L2.SG.RealConjugatorData.cMr C γw τ)).map
          (fun x : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS => fun i j => ((trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ))) * Matrix.of x * (trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ)))⁻¹) i j) := by
      have hcomp : (fun y : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) =>
          Matrix.of.symm (trG (C.Q τ) (C.Qi τ) ((s.pt.1 (vOf X τ))⁻¹ * y * s.pt.1 (vOf X τ)))) ∘
            (fun y => s0 (vOf X τ) * y * (s0 (vOf X τ))⁻¹) =
          (fun x : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS => fun i j => ((trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ))) * Matrix.of x * (trG (C.Q τ) (C.Qi τ) (s1 (vOf X τ)))⁻¹) i j) ∘
            Formalism.L2.SG.RealConjugatorData.cMr C γw τ := by
        rw [hFeq]
        funext y
        simp only [Function.comp_apply]
        rw [show (s0 (vOf X τ))⁻¹ * (s0 (vOf X τ) * y * (s0 (vOf X τ))⁻¹) * s0 (vOf X τ) = y by group]
      show ((m (vOf X τ)).map (fun y => s0 (vOf X τ) * y * (s0 (vOf X τ))⁻¹)).map _ = _
      rw [Measure.map_map hF (hcjm _), Measure.map_map hGm hcm, hcomp]
    rw [hg, hμ]
    exact hmove
end GlobalTheory.Amp.PinRoot
