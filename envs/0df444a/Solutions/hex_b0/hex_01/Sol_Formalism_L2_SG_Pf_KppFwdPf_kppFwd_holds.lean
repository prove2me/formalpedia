-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppFwdPf.kppFwd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:33:38.728662+00:00
-- url     : https://prove2.me/submissions/d7e14eaa-6012-4bac-ac63-50dc78a75f87

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocC
import Definitions.hex_fc.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppCharC
import Definitions.hex_60.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFwdPf
import Theorems.hex_71.hex_62.Thm_Formalism_L2_SG_Pf_KppFwdPf_n_pos
import Theorems.hex_98.hex_14.Thm_Formalism_L2_SG_Pf_KppFwdPf_ew_res
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_7d.hex_0b.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_t1
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_3d.hex_7a.Thm_Formalism_FN_WDiv_exists_eps
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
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
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_98.hex_af.Thm_Formalism_L2_SG_Pf_AllRowsKpp_r_eq
import Theorems.hex_32.hex_4b.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_rhoX_apply
import Theorems.hex_2f.hex_c0.Thm_Formalism_L2_SG_Pf_AllRowsRho_rhoB_spec
import Theorems.hex_a0.hex_00.Thm_Formalism_L2_SG_Pf_KppChar_card_wK
import Theorems.hex_39.hex_87.Thm_Formalism_L2_SG_Pf_KppChar_chi_split
import Theorems.hex_e2.hex_a1.Thm_Formalism_L2_SG_Pf_KppChar_eps_other
import Theorems.hex_8d.hex_76.Thm_Formalism_L2_SG_Pf_KppChar_exists_eps
import Theorems.hex_17.hex_ee.Thm_Formalism_L2_SG_Pf_KppChar_psiK_ne
import Theorems.hex_14.hex_00.Thm_Formalism_L2_SG_Pf_KppFrameW_conj_basis
import Theorems.hex_fd.hex_8b.Thm_Formalism_L2_SG_Pf_KppFrameW_entry
import Theorems.hex_e9.hex_59.Thm_Formalism_L2_SG_Pf_KppFrameW_exists_lifts
import Theorems.hex_c6.hex_d7.Thm_Formalism_L2_SG_Pf_KppFrameW_gram_lift
import Theorems.hex_33.hex_af.Thm_Formalism_L2_SG_Pf_KppFrameW_isRedBasis_of_gram
import Theorems.hex_30.hex_9d.Thm_Formalism_L2_SG_Pf_KppIdx_dM_sq
import Theorems.hex_06.hex_d2.Thm_Formalism_L2_SG_Pf_KppIdx_inv_super
import Theorems.hex_ea.hex_57.Thm_Formalism_L2_SG_Pf_KppIdx_jPred_conj
import Theorems.hex_31.hex_60.Thm_Formalism_L2_SG_Pf_KppIdx_wI_val
import Theorems.hex_92.hex_ae.Thm_Formalism_L2_SG_Pf_KppIdx_xI_val
import Theorems.hex_e1.hex_2e.Thm_Formalism_L2_SG_Pf_KppIdx_yI_val
import Theorems.hex_41.hex_da.Thm_Formalism_L2_SG_Pf_KppIdx_zI_val
import Theorems.hex_4e.hex_f4.Thm_Formalism_L2_SG_Pf_KppLoc_argC_int
import Theorems.hex_40.hex_59.Thm_Formalism_L2_SG_Pf_KppLoc_congC
import Theorems.hex_ef.hex_8a.Thm_Formalism_L2_SG_Pf_KppLoc_congCc
import Theorems.hex_64.hex_b3.Thm_Formalism_L2_SG_Pf_KppLoc_fr_L
import Theorems.hex_34.hex_24.Thm_Formalism_L2_SG_Pf_KppLoc_frd_L
import Theorems.hex_02.hex_d0.Thm_Formalism_L2_SG_Pf_KppLoc_gram
import Theorems.hex_d4.hex_a7.Thm_Formalism_L2_SG_Pf_KppLoc_quadratic_character_eq_additive
import Theorems.hex_c8.hex_19.Thm_Formalism_L2_SG_Pf_KppLoc_rv_val
import Theorems.hex_ec.hex_02.Thm_Formalism_L2_SG_Pf_KppLoc_shape
import Theorems.hex_9f.hex_fb.Thm_Formalism_L2_SG_Pf_KppLoc_sum_eq
import Theorems.hex_3c.hex_7b.Thm_Formalism_L2_SG_Pf_Tau_t2
import Theorems.hex_58.hex_3d.Thm_Formalism_L2_SG_Pf_UnipB_lvk_f
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_Pf_UnipB_lvk_inl
import Theorems.hex_33.hex_aa.Thm_Formalism_L2_SG_Pf_UnipB_lvk_w
import Theorems.hex_81.hex_f1.Thm_Formalism_L2_SG_Pf_n_pos
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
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
import Theorems.hex_3c.hex_9f.Thm_P2M_Formalism_L2_SG_Pf_KppChar_level_mem_wB__bf50c95a9a85
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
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
attribute [local simp] Formalism.L2.SG.Pf.KppIdx.wI_val
attribute [local simp] Formalism.L2.SG.Pf.KppIdx.xI_val
attribute [local simp] Formalism.L2.SG.Pf.KppIdx.yI_val
attribute [local simp] Formalism.L2.SG.Pf.KppIdx.zI_val
attribute [local simp] Formalism.L2.SG.Pf.KppLoc.rv_val
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_f
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_inl
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_w
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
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


section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.KppFwdPf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.RowDictPf
  PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW
  Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx Formalism.L2.SG.Pf.KppLoc Formalism.L2.SG.Pf.KppChar Formalism.L2.SG.Pf.AllRowsRho
  Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsKpp
variable {D : D7} (X : HidaSetting D)
private theorem exists_conj_rhoX_JPred_of_mem_K2 (kv : Σ k : Fin 2, D.nd.PlG k) :
    ∃ Pm : GL (Fin D.R.r) (ZMod (D.host.g kv.1)), ∀ x : KSub X.B.I, (x : X.B.I.Gf) ∈ X.K2 →
      JPred D.R.k D.R.rS ((Pm⁻¹ * rhoX X x kv * Pm : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) ∧
      ∃ t1 t2 : ZMod (D.host.g kv.1), CongW (w := wK X kv) (D.host.g kv.1) (argC X x) t1 ∧
        CongW (w := wc X.B.I (wK X kv)) (D.host.g kv.1) (argC X x) t2 ∧
        t1 + t2 = phiJ D.R.k D.R.rS ((Pm⁻¹ * rhoX X x kv * Pm : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
          Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) := by
  have hp := D.host.g_prime kv.1
  have hcard := card_wK X kv
  have hn := n_pos X
  have hg := level_mem_wB' X kv
  have : NeZero (D.host.g kv.1) := ⟨hp.ne_zero⟩
  obtain ⟨ob, hew, hsew⟩ := ew_res X kv
  have hgr := gram X ob hg hew hsew
  obtain ⟨c, hc⟩ := exists_lifts hp hcard (fr_L X ob)
  have hcL : ∀ j, c j ∈ X.B.I.L := fun j => (hc j).1
  have hcq : ∀ j, fr X ob j - iv X.B.I (c j) ∈ Lq X.B.I (wK X kv) := fun j => (hc j).2
  have hgc := gram_lift (frd_L X ob) hgr hcq
  have hbc : IsRedBasis0 X.B.I (wK X kv) c :=
    isRedBasis_of_gram hp hcard X.n_eq.symm (frd_L X ob) hcL hgc
  obtain ⟨P0, Q0, hPQ, hQP, hconj⟩ := conj_basis hp hcard X.n_eq.symm (redBX X kv).hb hbc
  have hdd : (dM D.R.rS D.R.k ob : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) *
      dM D.R.rS D.R.k ob = 1 := dM_sq ob
  have hPm : ∃ Pm : GL (Fin D.R.r) (ZMod (D.host.g kv.1)),
      (Pm : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) = P0 * dM D.R.rS D.R.k ob ∧
      ((Pm⁻¹ : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) =
        dM D.R.rS D.R.k ob * Q0 := by
    refine ⟨⟨P0 * dM D.R.rS D.R.k ob, dM D.R.rS D.R.k ob * Q0, ?_, ?_⟩, rfl, rfl⟩
    · rw [mul_assoc, ← mul_assoc (dM D.R.rS D.R.k ob), hdd, one_mul, hPQ]
    · rw [mul_assoc, ← mul_assoc Q0, hQP, one_mul, hdd]
  obtain ⟨Pm, hPm1, hPm2⟩ := hPm
  refine ⟨Pm, fun x hx => ?_⟩
  have hxK : (x : X.B.I.Gf) ∈ X.B.I.Kset := hx.1
  have hxi : (x : X.B.I.Gf)⁻¹ ∈ X.K2 := (Formalism.L2.SG.Closed.level_subgroup_is_group X).2.2.1 _ hx
  have hxiK : (x : X.B.I.Gf)⁻¹ ∈ X.B.I.Kset := hxi.1
  have hM : RedMatB X.B.I (wK X kv) (D.host.g kv.1) (redBX X kv).b (x : X.B.I.Gf)
      ((rhoX X x kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
        Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) := by
    rw [rhoX_apply]
    exact rhoB_spec (redBX X kv) x
  obtain ⟨N, hN⟩ := redMatB_exists X.B.I (wK X kv) hp hcard hbc hxK
  obtain ⟨N', hN'⟩ := redMatB_exists X.B.I (wK X kv) hp hcard hbc hxiK
  have hMN := hconj _ hxK _ N hM hN
  have hval : ((Pm⁻¹ * rhoX X x kv * Pm : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
      Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) =
      dM D.R.rS D.R.k ob * N * dM D.R.rS D.R.k ob := by
    rw [Units.val_mul, Units.val_mul, hPm1, hPm2]
    calc dM D.R.rS D.R.k ob * Q0 * ((rhoX X x kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
            Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) * (P0 * dM D.R.rS D.R.k ob)
        = dM D.R.rS D.R.k ob * Q0 * (((rhoX X x kv : GL (Fin D.R.r) (ZMod (D.host.g kv.1))) :
            Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g kv.1))) * P0) * dM D.R.rS D.R.k ob := by
          simp only [mul_assoc]
      _ = dM D.R.rS D.R.k ob * (Q0 * P0) * N * dM D.R.rS D.R.k ob := by
          rw [hMN]
          simp only [mul_assoc]
      _ = dM D.R.rS D.R.k ob * N * dM D.R.rS D.R.k ob := by
          rw [hQP, mul_one]
  have hW := entry (frd_L X ob) hcL hcq hgc hxK hN
  have hW' := entry (frd_L X ob) hcL hcq hgc hxiK hN'
  have hJ := shape X ob hg hew hsew hp hcard hn hx hW
  have hJ' := shape X ob hg hew hsew hp hcard hn hxi hW'
  have hmul : N * N' = 1 := by
    have h1 := redMatB_mul X.B.I (wK X kv) hp hcard hcL hxK hN hN'
    rw [mul_inv_cancel] at h1
    exact redMatB_unique X.B.I (wK X kv) hp hcard X.n_eq.symm hbc h1 (redMatB_one X.B.I (wK X kv) hp c)
  have hinv := inv_super hJ hJ' hmul
  rw [hval]
  exact ⟨jPred_conj (hrD D) ob hJ, tW (D := D) ob N, tWc (D := D) ob N', congC X ob hew hxK hW,
    congCc X ob hsew hxK hW', sum_eq ob hinv⟩
end Formalism.L2.SG.Pf.KppFwdPf
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppFwdPf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.RowDictPf
  PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW
  Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx Formalism.L2.SG.Pf.KppLoc Formalism.L2.SG.Pf.KppChar Formalism.L2.SG.Pf.AllRowsRho
  Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsKpp
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.KppFwdPf
theorem _root_.solution : KppFwd X := by
  have hs : D.R.m / 2 - 1 = D.R.rS := by
    have h1 := r_eq D
    have h2 := hrD D
    omega
  choose Pm hPm using exists_conj_rhoX_JPred_of_mem_K2 X
  choose ε hε1 hεP using exists_eps X
  have hε : ∀ kv : (Σ k : Fin 2, D.nd.PlG k),
      ε kv ∈ Ideal.span {((D.host.g (1 - kv.1) : ℕ) : 𝓞 X.B.I.E)} :=
    fun kv => eps_other X kv (hεP kv) (1 - kv.1) (other_ne kv.1)
  unfold KppFwd
  refine ⟨Pm, fun kv => psiK X (ε kv) (hε kv), fun kv => psiK_ne X (hε1 kv) (hεP kv) (hε kv), ?_⟩
  intro x hx
  rw [hs]
  choose t1 t2 h1 h2 h12 using fun kv => (hPm kv x hx).2
  refine ⟨fun kv => (hPm kv x hx).1, ?_⟩
  rw [quadratic_character_eq_additive X (x : X.B.I.Gf), chi_split X ε hε1 hεP hε (n_pos X) (argC_int X hx.1) t1 t2 h1 h2]
  exact Finset.prod_congr rfl fun kv _ => by rw [h12 kv]
end Formalism.L2.SG.Pf.KppFwdPf
