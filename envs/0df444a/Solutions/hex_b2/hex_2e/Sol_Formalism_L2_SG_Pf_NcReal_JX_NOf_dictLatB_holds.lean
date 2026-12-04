-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.dictLatB_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:04.096201+00:00
-- url     : https://prove2.me/submissions/d09be43e-78ff-4f7d-ba37-949e3ef6b6d1

import Mathlib
import Definitions.hex_0d.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_HTAaLbMem
import Definitions.hex_bb.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatCut
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a4.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatB
import Theorems.hex_c6.hex_90.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatB_pW_nf
import Theorems.hex_9d.hex_90.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatB_pW_nw
import Theorems.hex_65.hex_51.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatB_pW_sum
import Theorems.hex_a0.hex_59.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatB_inv_up
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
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
import Theorems.hex_ac.hex_a5.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_dual
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8d.hex_a5.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_XB
import Theorems.hex_a2.hex_22.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_Xq_det
import Theorems.hex_17.hex_85.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_Xq_diag
import Theorems.hex_cd.hex_d3.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_Xq_expand
import Theorems.hex_4c.hex_3a.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_Xq_lower
import Theorems.hex_fe.hex_60.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_decomp
import Theorems.hex_44.hex_65.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_hT_sumR
import Theorems.hex_0a.hex_a2.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_nw
import Theorems.hex_7e.hex_3c.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_add
import Theorems.hex_32.hex_c8.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_inW
import Theorems.hex_d5.hex_16.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_pW_sum_e
import Theorems.hex_49.hex_62.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_row
import Theorems.hex_b2.hex_f0.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_SS_aaD
import Theorems.hex_87.hex_1b.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_SS_inv
import Theorems.hex_9d.hex_ab.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_SS_mul
import Theorems.hex_3e.hex_c1.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_aa_ne
import Theorems.hex_77.hex_e8.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_hT_aaLb_mem
import Theorems.hex_5f.hex_23.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_mem_hermitianStandardLattice_iff_pairing_integral
import Theorems.hex_e1.hex_14.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_one_mem_aa
import Theorems.hex_a9.hex_af.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_shape_inv
import Theorems.hex_98.hex_f9.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_shape_mul
import Theorems.hex_fd.hex_24.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_LatA_smul_aaLb
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_59.hex_95.Thm_Formalism_MainNotions_LocalModelPeriodLattices_decomp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
import Theorems.hex_03.hex_ec.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_dual_gmap_26cec8bbfb30
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open LatB LatA Alg
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution : DictLatB := by
  intro D X u n hn hLQ
  obtain ⟨hXs, hxs, hMs⟩ := hLQ
  have hup : ∀ b a, a < b → Xq X n b a = 0 := fun b a h => Xq_lower hn h
  have hd : ∀ a, Xq X n a a = 1 := Xq_diag hn
  have hXs' : ∀ b a, b < a → Xq X n b a ∈ aaD D b * (aaD D a)⁻¹ := hXs
  have hMs' : ∀ b a, Mq X n b a ∈ aaD D b * aaD D a := hMs
  have hXinv := shape_inv (Xq X n) hup hd hXs'
  obtain ⟨hYup, hYd⟩ := inv_up (Xq X n) hup hd
  have hdet : IsUnit (Xq X n).det := by rw [Xq_det hn]; exact isUnit_one
  have hAeq : Xq X n * Mq X n = Aq X n := by
    unfold Mq; rw [Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
  have hA : ∀ b a, Aq X n b a ∈ aaD D b * aaD D a := by
    rw [← hAeq]; exact shape_mul (Xq X n) (Mq X n) hup hd hXs' hMs'
  have hBeq : Bq (X := X) n = ((Xq X n)⁻¹)ᴴ := by
    have h := XB hn
    rw [Matrix.conjTranspose_nonsing_inv]
    exact (Matrix.inv_eq_right_inv h).symm
  have hB : ∀ d a, Bq (X := X) n d a ∈ (aaD D d)⁻¹ * aaD D a := by
    intro d a
    rw [hBeq, Matrix.conjTranspose_apply]
    rcases lt_trichotomy a d with h | h | h
    · rw [mul_comm]; exact SS_mul (SS_aaD a) (SS_inv (SS_aaD d)) _ (hXinv a d h)
    · subst h; rw [hYd, star_one, mul_comm]; exact one_mem_aa a
    · rw [hYup a d h, star_zero]; exact Submodule.zero_mem _

  have hsub : ∀ x ∈ (VS D).L0, n x ∈ (VS D).L0 := by
    intro x hx
    obtain ⟨hf, he, hw⟩ := (mem_hermitianStandardLattice_iff_pairing_integral X x).1 hx
    have hwW : InW X (pW X x) := pW_inW X x
    have hnx : n x = ∑ c, (VS D).hT (X.fY c) x • n (X.eX c) + ∑ c, (VS D).hT (X.eX c) x • n (X.fY c) +
        n (pW X x) := by
      conv_lhs => rw [decomp X x]
      simp only [map_add, map_sum, map_smul]
    rw [mem_hermitianStandardLattice_iff_pairing_integral X]
    refine ⟨fun b => ?_, fun b => ?_, ?_⟩
    · rw [hnx, map_add, map_add, hT_sumR, hT_sumR, row hn b hwW]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => ?_)
        (Submodule.sum_mem _ fun c _ => ?_)) (hT_aaLb_mem X (hxs b) hw)
      · show (VS D).hT (X.fY c) x * Xq X n b c ∈ aaD D b
        rcases lt_trichotomy c b with h | h | h
        · rw [hup b c h, mul_zero]; exact Submodule.zero_mem _
        · subst h; rw [hd, mul_one]; exact hf c
        · have e : aaD D c * (aaD D b * (aaD D c)⁻¹) = aaD D b := by
            rw [mul_comm, mul_assoc, inv_mul_cancel₀ (aa_ne c), mul_one]
          rw [← e]; exact FractionalIdeal.mul_mem_mul (hf c) (hXs' b c h)
      · show (VS D).hT (X.eX c) x * Aq X n b c ∈ aaD D b
        have e : (aaD D c)⁻¹ * (aaD D b * aaD D c) = aaD D b := by
          rw [mul_comm, mul_assoc, mul_inv_cancel₀ (aa_ne c), mul_one]
        rw [← e]; exact FractionalIdeal.mul_mem_mul (he c) (hA b c)
    · rw [hnx, map_add, map_add, hT_sumR, hT_sumR]
      have h1 : ∀ c, (VS D).hT (X.eX b) (n (X.eX c)) = 0 := fun c => by
        rw [Xq_expand hn c, hT_sumR]; simp only [X.ee, mul_zero, Finset.sum_const_zero]
      have h2 : (VS D).hT (X.eX b) (n (pW X x)) = 0 := by
        rw [nw hn hwW, map_add, hT_sumR, (hwW b).1, zero_add]
        simp only [X.ee, mul_zero, Finset.sum_const_zero]
      simp only [h1, h2, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
      refine Submodule.sum_mem _ fun c _ => ?_
      show (VS D).hT (X.eX c) x * Bq (X := X) n b c ∈ (aaD D b)⁻¹
      have e : (aaD D c)⁻¹ * ((aaD D b)⁻¹ * aaD D c) = (aaD D b)⁻¹ := by
        rw [mul_comm, mul_assoc, mul_inv_cancel₀ (aa_ne c), mul_one]
      rw [← e]; exact FractionalIdeal.mul_mem_mul (he c) (hB b c)
    · rw [hnx, pW_add, pW_add, pW_sum, pW_sum, pW_nw hn hwW]
      have h1 : ∀ c, pW X (n (X.eX c)) = 0 := fun c => by rw [Xq_expand hn c, pW_sum_e]
      simp only [h1, smul_zero, Finset.sum_const_zero, zero_add, pW_nf hn]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => ?_) hw
      rw [smul_neg, Finset.smul_sum]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun d _ => ?_)
      rw [smul_smul]
      refine smul_aaLb X ?_ (hxs d)
      have e : (aaD D c)⁻¹ * ((aaD D d)⁻¹ * aaD D c) = (aaD D d)⁻¹ := by
        rw [mul_comm, mul_assoc, mul_inv_cancel₀ (aa_ne c), mul_one]
      rw [← e]; exact FractionalIdeal.mul_mem_mul (he c) (hB d c)

  have hle : Formalism.HermitianLatticesTheory.gmap n (VS D).L0 ≤ (VS D).L0 := by
    intro y hy
    rw [Formalism.HermitianLatticesTheory.isomAct_mem_gmap] at hy
    have := hsub _ hy
    rwa [LinearEquiv.apply_symm_apply] at this
  have hU0 : Formalism.HermitianLatticesTheory.dual (VS D).hT (VS D).L0 = (VS D).L0 := (VS D).baseLattice_isUnimodular
  have hUg : Formalism.HermitianLatticesTheory.dual (VS D).hT (Formalism.HermitianLatticesTheory.gmap n (VS D).L0) = Formalism.HermitianLatticesTheory.gmap n (VS D).L0 := by
    rw [Formalism.MainNotions.BridgeLemma₂.c3sub_dual_gmap _ n hn.1, hU0]
  refine le_antisymm hle ?_
  intro x hx
  rw [← hUg, Formalism.HermitianLatticesTheory.isomAct_mem_dual]
  rw [← hU0, Formalism.HermitianLatticesTheory.isomAct_mem_dual] at hx
  exact fun y hy => hx y (hle hy)
end Formalism.L2.SG.Pf.NcReal.JX.NOf
