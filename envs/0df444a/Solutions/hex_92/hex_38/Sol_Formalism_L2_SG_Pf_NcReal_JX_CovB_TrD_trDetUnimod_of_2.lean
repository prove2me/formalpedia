-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.trDetUnimod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:39:32.865953+00:00
-- url     : https://prove2.me/submissions/6b829ea0-2705-43fa-9b17-8cb5be430bf2

import Mathlib
import Definitions.hex_73.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRa
import Definitions.hex_34.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolIdxK
import Definitions.hex_6f.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_BaseLatticeLe
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_12.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FinrankSpanLb
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Theorems.hex_08.hex_29.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_Lb_le_Ldual
import Theorems.hex_1a.hex_16.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_fg_Lb
import Theorems.hex_b9.hex_03.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_fg_of_smul_le
import Theorems.hex_fa.hex_ae.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_dDual_eq
import Theorems.hex_46.hex_53.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_absNorm_mem_smul
import Theorems.hex_be.hex_ef.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_idx_dual
import Theorems.hex_77.hex_b9.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_aaD_inv
import Theorems.hex_91.hex_a7.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_smul_aaLbS
import Theorems.hex_1d.hex_3f.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_idx_M
import Theorems.hex_54.hex_71.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_trB_sum_left
import Theorems.hex_d1.hex_fd.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_det_gr_change
import Theorems.hex_89.hex_48.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_basis_expand
import Theorems.hex_27.hex_8f.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_fin_Z
import Theorems.hex_38.hex_dc.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_finrank_eq_of_sandwich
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
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_4a.hex_55.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_Lb_le_aaLbS
import Theorems.hex_e0.hex_1e.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_fg_aaLbS
import Theorems.hex_bc.hex_e8.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_absNorm_ddS_ideal
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a5.hex_82.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_transpose
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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



set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
open Formalism.L2.SG.Pf.NcReal.JX.CovB.IdxK
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
theorem _root_.solution (hH : DetHOne) : TrDetUnimod := by
  intro D X b N m hN
  classical
  have hMfg : (aaLbS X b).FG := fg_aaLbS X b
  have hLfg : X.Lb.FG := fg_Lb X

  set I := Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI D ^ (D.R.rS - (b : ℕ))
  have hIb : I ≠ ⊥ := Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI_ne_bot _
  have haM : Ideal.span {((Ideal.absNorm I : ℕ) : 𝓞 D.host.E)} • aaLbS X b ≤ X.Lb :=
    (absNorm_mem_smul _ _).trans (smul_aaLbS X b).le
  have ha0 : Ideal.absNorm I ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 hIb
  have h𝔇 : differentIdeal ℤ (𝓞 D.host.E) ≠ ⊥ := differentIdeal_ne_bot
  have haD : Ideal.span {((Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.E)) : ℕ) : 𝓞 D.host.E)} • Ldual X ≤ X.Lb :=
    (absNorm_mem_smul _ _).trans (dDual_eq X).le
  have ha0' : Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.E)) ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 h𝔇
  have hLdfg : (Ldual X).FG := fg_of_smul_le _ (by exact_mod_cast ha0') haD hLfg

  have hMfin : Module.Finite ℤ ((aaLbS X b).restrictScalars ℤ) := Module.Finite.of_basis m
  have hrM : Module.finrank ℤ ((aaLbS X b).restrictScalars ℤ) = N := by rw [Module.finrank_eq_card_basis m, Fintype.card_fin]
  have hrL : Module.finrank ℤ (X.Lb.restrictScalars ℤ) = N := by
    rw [finrank_eq_of_sandwich X.Lb (aaLbS X b) hLfg hMfg (Lb_le_aaLbS X b) _ ha0 haM, hrM]
  have hrLd : Module.finrank ℤ ((Ldual X).restrictScalars ℤ) = N := by
    rw [← finrank_eq_of_sandwich X.Lb (Ldual X) hLfg hLdfg (Lb_le_Ldual X) _ ha0' haD, hrL]
  have := fin_Z X.Lb hLfg
  have := fin_Z (Ldual X) hLdfg
  have : Module.Free ℤ (X.Lb.restrictScalars ℤ) := Module.free_of_finite_type_torsion_free'
  have : Module.Free ℤ ((Ldual X).restrictScalars ℤ) := Module.free_of_finite_type_torsion_free'
  let ℓ : Module.Basis (Fin N) ℤ (X.Lb.restrictScalars ℤ) := Module.finBasisOfFinrankEq ℤ _ hrL
  let ℓs : Module.Basis (Fin N) ℤ ((Ldual X).restrictScalars ℤ) := Module.finBasisOfFinrankEq ℤ _ hrLd

  have hLM : X.Lb.toAddSubgroup ≤ (aaLbS X b).toAddSubgroup := Lb_le_aaLbS X b
  have e1 := AddSubgroup.relIndex_eq_natAbs_det X.Lb.toAddSubgroup (aaLbS X b).toAddSubgroup hLM ℓ m
  rw [idx_M X b] at e1
  let vA : Fin N → (aaLbS X b).restrictScalars ℤ := fun i => ⟨ℓ i, hLM (SetLike.coe_mem _)⟩
  let A := m.toMatrix vA
  have e1' : (m.det vA).natAbs = (((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) := e1.symm
  rw [Module.Basis.det_apply] at e1'
  have hA : ∀ j, ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V) = ∑ i, A i j • ((m i : (aaLbS X b).restrictScalars ℤ) : (VS D).V) :=
    fun j => basis_expand m vA j
  have hGA := det_gr_change (fun i => ((m i : (aaLbS X b).restrictScalars ℤ) : (VS D).V))
    (fun j => ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V)) A hA

  have hLLd : X.Lb.toAddSubgroup ≤ (Ldual X).toAddSubgroup := Lb_le_Ldual X
  have e2 := AddSubgroup.relIndex_eq_natAbs_det X.Lb.toAddSubgroup (Ldual X).toAddSubgroup hLLd ℓ ℓs
  rw [idx_dual X] at e2
  let vC : Fin N → (Ldual X).restrictScalars ℤ := fun i => ⟨ℓ i, hLLd (SetLike.coe_mem _)⟩
  let C := ℓs.toMatrix vC
  have e2' : (ℓs.det vC).natAbs = (discr D.host.E).natAbs ^ (D.R.k + 1) := e2.symm
  rw [Module.Basis.det_apply] at e2'
  have hC : ∀ j, ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V) = ∑ k, C k j • ((ℓs k : (Ldual X).restrictScalars ℤ) : (VS D).V) :=
    fun j => basis_expand ℓs vC j
  let H := Matrix.of fun k j => Algebra.trace ℚ D.host.E ((VS D).hT (ℓs k : (VS D).V) (ℓ j : (VS D).V))
  have hGC : Gr (fun j => ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V)) = (C.map (Int.cast : ℤ → ℚ)).transpose * H := by
    ext i j
    simp only [Gr, H, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [hC i, trB_sum_left]
  have hdetC : (C.map (Int.cast : ℤ → ℚ)).det = ((C.det : ℤ) : ℚ) := by
    have := (RingHom.map_det (Int.castRingHom ℚ) C).symm
    simpa using this
  have hHdet := hH X ℓ ℓs

  have hGm : (Gr (fun i => ((m i : (aaLbS X b).restrictScalars ℤ) : (VS D).V))) =
      Matrix.of fun i j => Algebra.trace ℚ D.host.E ((VS D).hT (m i : (VS D).V) (m j : (VS D).V)) := rfl
  rw [← hGm]
  have hAz : ((A.det : ℤ) : ℚ) ^ 2 = (((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) : ℕ) : ℚ) ^ 2 := by
    rw [← e1', Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hLdet : |(Gr (fun j => ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V))).det| =
      (((discr D.host.E).natAbs ^ (D.R.k + 1) : ℕ) : ℚ) := by
    rw [hGC, Matrix.det_mul, Matrix.det_transpose, hdetC, abs_mul, hHdet, mul_one, ← e2', Nat.cast_natAbs, Int.cast_abs]
  have hA0 : ((A.det : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have : (((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) : ℕ) : ℚ) = 0 := by
      have := hAz; rw [h0] at this; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm
    have hne : (discr D.host.F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero _)
    exact_mod_cast (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hne))) (by exact_mod_cast this)
  have key : |(Gr (fun i => ((m i : (aaLbS X b).restrictScalars ℤ) : (VS D).V))).det| =
      (((discr D.host.E).natAbs ^ (D.R.k + 1) : ℕ) : ℚ) /
        (((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) : ℕ) : ℚ) ^ 2 := by
    have hP : (((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) : ℕ) : ℚ) ≠ 0 := by
      have hne : (discr D.host.F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero _)
      exact_mod_cast pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hne))
    rw [← hLdet, hGA, abs_mul, abs_pow, sq_abs, hAz]
    field_simp
  rw [key]

  have hN2 : (FractionalIdeal.absNorm (aaD D b) : ℚ) =
      ((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ)) : ℕ) : ℚ)⁻¹ := by
    rw [aaD_inv b, map_inv₀, FractionalIdeal.coeIdeal_absNorm, map_pow, Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI,
      Formalism.L2.SG.Pf.NcReal.JX.CovB.absNorm_ddS_ideal]
  rw [hN2]
  have hF : ((discr D.host.F : ℤ) : ℚ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero _
  have hF' : |((discr D.host.F : ℤ) : ℚ)| ≠ 0 := abs_ne_zero.2 hF
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rw [inv_pow]
  field_simp
  ring
end Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
