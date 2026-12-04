-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.red_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:30:08.611027+00:00
-- url     : https://prove2.me/submissions/5529330f-092b-4d4e-94cf-c856a61b3c8c

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLinearIndependentOfRatIndependent
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_40.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdeleCoverModFieldShrunkCompactStatement
import Definitions.hex_ca.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SkewHermitianAdelicCoverOfAdeleCoverStatement
import Definitions.hex_5c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactAdelesRationalPointsFiniteEventuallyZeroStatement
import Definitions.hex_16.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinityStatement
import Definitions.hex_22.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRpowOfFibreCardLeStatement
import Definitions.hex_3f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntGeneratorsCardEqOfIsLatticePiStatement
import Definitions.hex_c7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentVecMulOfSpanRatStatement
import Definitions.hex_4a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GramDetIndexSublatticeStatement
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MatrixInvEntriesBoundedStatement
import Definitions.hex_57.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslateStatement
import Definitions.hex_21.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmAdeleSplitComplexFiniteAdelesStatement
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TotallyComplexSpanEmbeddingsAndFinrankStatement
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Theorems.hex_54.hex_9f.Thm_GlobalTheory_Eis_Conv_det_gram_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_ea.hex_8a.Thm_GlobalTheory_SW_exists_linearIndependent_prod_norm_le
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_cc.hex_16.Thm_GlobalTheory_T_exists_bound_inv_entries_of_bounded_entries
import Theorems.hex_22.hex_9d.Thm_GlobalTheory_T_exists_int_span_generators_of_isLattice_pi
import Theorems.hex_5f.hex_85.Thm_GlobalTheory_T_gram_det_eq_sq_mul_gram_det_of_mem_span
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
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
import Theorems.hex_ac.hex_fc.Thm_P2M_GlobalTheory_T_linearIndependent_vecMul_of_span_rat__bc866713cde8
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.spanCovol_bot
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
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Module
namespace GlobalTheory.Eis.Conv
theorem _root_.solution (E : Type) [Field E] [NumberField E] (R : Type) [NormedCommRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] (τ : E →+* R) (hτ : Submodule.span ℝ (Set.range τ) = ⊤) (hd : finrank ℝ R = finrank ℚ E)
    (n : ℕ) : ∃ (M : ℕ) (C : ℝ), 0 < M ∧ ∀ (Λ : Submodule (𝓞 E) (Fin n → E)), Submodule.IsLattice E Λ →
      ∀ g : GL (Fin n) R, ∃ (δ : GL (Fin n) E) (l : Fin n → ℤ) (c : GL (Fin n) R), (∀ i, δ.1 i ∈ Λ) ∧
        (∀ x ∈ Λ, ∃ y : Fin n → 𝓞 E, (M : E) • x = (fun i => (y i : E)) ᵥ* δ.1) ∧
        (∀ i j, ‖c.1 i j‖ ≤ C ∧ ‖c⁻¹.1 i j‖ ≤ C) ∧
        δ.1.map τ * g.1 = diagonal (fun i => algebraMap ℝ R (2 ^ l i)) * c.1 := by
  classical
  haveI : Nontrivial R := Module.nontrivial_of_finrank_pos (R := ℝ) (hd ▸ finrank_pos)
  let ε := toEuclidean (E := Fin n → R)
  let κ := Σ _ : Fin n, Free.ChooseBasisIndex ℤ (𝓞 E)
  have hκ : Fintype.card κ = finrank ℚ E * n := by
    simp [κ, ← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, mul_comm]
  let fam : Matrix (Fin n) (Fin n) R → κ → Fin n → R := fun c p => τ (integralBasis E p.2) • c p.1
  let G : Matrix (Fin n) (Fin n) R → ℝ := fun c => (gram ℝ fun p => ε (fam c p)).det
  have hGc : Continuous G := Continuous.matrix_det (continuous_matrix fun p q => by
    simp only [gram_apply, fam]; fun_prop)
  have hG1 : ∀ c, G c ≠ 0 → IsUnit c := fun c h => by
    have h1 : LinearIndependent ℝ (fam c) :=
      LinearIndependent.of_comp ε.toLinearEquiv.toLinearMap (det_gram_ne_zero_iff_linearIndependent.1 h)
    have h2 := h1.span_eq_top_of_card_eq_finrank' (by rw [hκ, finrank_pi_fintype, hd]; simp [mul_comm])
    refine vecMul_surjective_iff_isUnit.1 fun x => ?_
    have h3 : Submodule.span ℝ (Set.range (fam c)) ≤ (LinearMap.range (vecMulLinear c)).restrictScalars ℝ := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨Pi.single p.1 (τ (integralBasis E p.2)), by simp [fam, single_vecMul]; rfl⟩
    exact h3 (h2 ▸ Submodule.mem_top)
  have hG2 : ∀ c : GL (Fin n) R, G c.1 ≠ 0 := fun c => by
    have h1 := GlobalTheory.T.linearIndependent_vecMul_of_span_rat' E R τ hτ hd n κ (Pi.basis fun _ => integralBasis E) hκ (Basis.span_eq _) c
    refine det_gram_ne_zero_iff_linearIndependent.2 ?_
    have h2 := h1.map' ε.toLinearEquiv.toLinearMap ε.toLinearEquiv.ker
    refine (show _ = fun p => ε (fam c.1 p) from funext fun p => ?_) ▸ h2
    have : (fun i => τ ((Pi.basis fun _ => integralBasis E) p i)) = Pi.single p.1 (τ (integralBasis E p.2)) := by
      ext i; simp [Pi.single_apply, apply_ite τ]
    simp only [Function.comp, this, single_vecMul]; rfl
  set c₀ : ℝ := (Fintype.card (Fin (finrank ℚ E * n)) : ℝ) ^ ((Fintype.card (Fin (finrank ℚ E * n)) : ℝ) / 2) with hc₀
  have hc₀' : 0 ≤ c₀ := by positivity
  set c₁ : ℝ := ((2 ^ finrank ℚ E) ^ n * c₀) ^ 2 + 1 with hc₁
  have hc₁' : 0 < c₁ := by positivity
  obtain ⟨C, hC1, hC2⟩ := GlobalTheory.T.exists_bound_inv_entries_of_bounded_entries R n G hGc hG1 ‖ε.symm.toContinuousLinearMap‖ c₁⁻¹ (inv_pos.2 hc₁')
  refine ⟨⌈c₁ * C⌉₊.factorial, max C ‖ε.symm.toContinuousLinearMap‖, Nat.factorial_pos _, fun Λ hΛ g => ?_⟩
  obtain ⟨u, hu, hu'⟩ := GlobalTheory.T.exists_int_span_generators_of_isLattice_pi E n Λ hΛ
  let φ : (Fin n → E) →ₗ[ℤ] EuclideanSpace ℝ (Fin (finrank ℝ (Fin n → R))) := AddMonoidHom.toIntLinearMap
    { toFun := fun x => ε ((fun i => τ (x i)) ᵥ* g.1)
      map_zero' := by simp [← Pi.zero_def]
      map_add' := fun x y => by rw [← map_add, ← add_vecMul]; simp [← Pi.add_def] }
  have hφ : ∀ x, φ x = ε ((fun i => τ (x i)) ᵥ* g.1) := fun _ => rfl
  have hφu : LinearIndependent ℝ fun k => φ (u k) :=
    (GlobalTheory.T.linearIndependent_vecMul_of_span_rat' E R τ hτ hd n _ u (Fintype.card_fin _) hu' g).map' ε.toLinearEquiv.toLinearMap ε.toLinearEquiv.ker
  obtain ⟨w, hw, hwu, hle⟩ := GlobalTheory.SW.exists_linearIndependent_prod_norm_le (E := E) (N := n) (Fintype.card_fin _) φ u hφu
  have hGu : 0 < (gram ℝ fun k => φ (u k)).det := (posDef_gram_of_linearIndependent hφu).det_pos
  obtain ⟨δ, hδ⟩ : IsUnit (of w) := linearIndependent_rows_iff_isUnit.1 hw
  have hw0 : ∀ i, 0 < ‖φ (w i)‖ := fun i => norm_pos_iff.2 fun h => hw.ne_zero i (funext fun k => τ.injective (by
    have := (vecMul_injective_of_isUnit g.isUnit) ((ε.map_eq_zero_iff.1 h).trans (zero_vecMul _).symm)
    rw [Pi.zero_apply, map_zero]; exact congrFun this k))
  choose l hl using fun i => exists_mem_Ioc_zpow (hw0 i) one_lt_two
  let s : Rˣ := Units.map (algebraMap ℝ R).toMonoidHom (Units.mk0 2 two_ne_zero)
  have hs : ∀ z : ℤ, (s ^ z).1 = algebraMap ℝ R (2 ^ z) := fun z => by
    rw [← map_zpow]
    exact congrArg (algebraMap ℝ R) (Units.val_zpow_eq_zpow_val _ _)
  set c : GL (Fin n) R := (dg s fun i => l i + 1)⁻¹ * (bc τ δ * g) with hc
  have h1 : δ.1.map τ * g.1 = diagonal (fun i => algebraMap ℝ R (2 ^ (l i + 1))) * c.1 := by
    rw [← funext fun i => hs (l i + 1)]
    exact congrArg Units.val (mul_inv_cancel_left (dg s fun i => l i + 1) (bc τ δ * g)).symm
  have h2 : ∀ i, (fun k => τ (w i k)) ᵥ* g.1 = (2 : ℝ) ^ (l i + 1) • c.1 i := fun i => funext fun k => by
    have := congrFun (congrFun h1 i) k
    rw [diagonal_mul, hδ, ← Algebra.smul_def] at this
    exact this
  have h3 : ∀ i j, ‖c.1 i j‖ ≤ ‖ε.symm.toContinuousLinearMap‖ := fun i j => by
    have h4 := (hl i).2
    rw [hφ, h2, map_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_le_iff_le_one_right (by positivity)] at h4
    refine (norm_le_pi_norm _ j).trans ?_
    simpa using ε.symm.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl h4
  let v : κ → Fin n → E := fun p => integralBasis E p.2 • w p.1
  have hv : ∀ p : κ, v p = RingOfIntegers.basis E p.2 • w p.1 := fun p => by
    simp only [v, integralBasis_apply]; rfl
  obtain ⟨m, hm1, hm2⟩ := GlobalTheory.T.gram_det_eq_sq_mul_gram_det_of_mem_span _ _ _ κ φ u v (by rw [hκ, Fintype.card_fin])
    fun p => (hu _).1 (hv p ▸ Λ.smul_mem _ ((hu _).2 (hwu _)))
  have h5 : ∀ p : κ, φ (v p) = (2 : ℝ) ^ (l p.1 + 1) • ε (fam c.1 p) := fun p => by
    rw [hφ, ← map_smul, ← smul_comm, ← h2, ← smul_vecMul]
    congr 2; ext i; exact map_mul τ _ _
  simp only [h5, det_gram_smul] at hm1
  have h6 : ∏ p : κ, (2 : ℝ) ^ (l p.1 + 1) ≤ (2 ^ finrank ℚ E) ^ n * ∏ i, ‖φ (w i)‖ ^ finrank ℚ E := by
    rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, ← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
    calc _ ≤ ∏ i, (2 * ‖φ (w i)‖) ^ finrank ℚ E := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
          pow_le_pow_left₀ (by positivity) (by rw [zpow_add_one₀ two_ne_zero]; linarith [(hl i).1]) _
      _ = _ := by simp [mul_pow, Finset.prod_mul_distrib]
  have h7 : (∏ p : κ, (2 : ℝ) ^ (l p.1 + 1)) ^ 2 ≤ c₁ * (gram ℝ fun k => φ (u k)).det := by
    refine (pow_le_pow_left₀ (by positivity) (h6.trans (mul_le_mul_of_nonneg_left hle (by positivity))) 2).trans ?_
    rw [← mul_assoc, mul_pow, Real.sq_sqrt hGu.le]
    exact mul_le_mul_of_nonneg_right (by linarith) hGu.le
  have hG0 : 0 ≤ G c.1 := (posSemidef_gram ℝ _).det_nonneg
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hm1
    exact mul_ne_zero (by positivity) (hG2 c) hm1
  have h8 : (m : ℝ) ^ 2 ≤ c₁ * G c.1 := by
    refine le_of_mul_le_mul_right ?_ hGu
    rw [← hm1, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h7 hG0
  have hm3 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have h9 : m ∣ ⌈c₁ * C⌉₊.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hm0) (by
    refine Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _))
    nlinarith [mul_le_mul_of_nonneg_left (hC1 c.1 h3) hc₁'.le])
  refine ⟨δ, _, c, fun i => hδ ▸ (hu _).2 (hwu i), fun x hx => ?_, fun i j => ⟨(h3 i j).trans (le_max_right _ _),
    (hC2 c h3 ((inv_le_iff_one_le_mul₀' hc₁').2 (by nlinarith)) i j).trans (le_max_left _ _)⟩, h1⟩
  have h10 : ∀ z ∈ Submodule.span ℤ (Set.range v), ∃ y : Fin n → 𝓞 E, z = (fun i => (y i : E)) ᵥ* δ.1 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨p, rfl⟩ := h
      refine ⟨Pi.single p.1 (RingOfIntegers.basis E p.2), ?_⟩
      have : (fun i => ((Pi.single p.1 (RingOfIntegers.basis E p.2) : Fin n → 𝓞 E) i : E)) =
          Pi.single p.1 (integralBasis E p.2) := by
        ext i
        by_cases h : i = p.1
        · subst h; simp [integralBasis_apply]
        · simp [h]
      rw [this, single_vecMul, hδ]; rfl
    | zero => exact ⟨0, by simp [← Pi.zero_def]⟩
    | add _ _ _ _ h h' =>
      obtain ⟨y, rfl⟩ := h; obtain ⟨y', rfl⟩ := h'
      exact ⟨y + y', by rw [← add_vecMul]; simp [← Pi.add_def]⟩
    | smul a _ _ h =>
      obtain ⟨y, rfl⟩ := h
      exact ⟨a • y, by rw [← smul_vecMul]; congr 1⟩
  obtain ⟨r, hr⟩ := h9
  refine h10 _ ?_
  have h11 : (m : ℤ) • x ∈ Submodule.span ℤ (Set.range v) :=
    (Submodule.span_le (p := (Submodule.span ℤ (Set.range v)).comap (LinearMap.lsmul ℤ _ (m : ℤ)))).2
      (by rintro _ ⟨i, rfl⟩; exact hm2 i) ((hu x).1 hx)
  convert Submodule.smul_mem _ (r : ℤ) h11 using 1
  rw [hr, smul_smul, ← Int.cast_smul_eq_zsmul E]
  push_cast; rw [mul_comm]
end GlobalTheory.Eis.Conv
