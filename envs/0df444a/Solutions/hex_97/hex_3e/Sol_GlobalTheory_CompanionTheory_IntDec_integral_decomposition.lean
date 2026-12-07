-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IntDec.integral_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:42:41.142395+00:00
-- url     : https://prove2.me/submissions/043be359-cb1a-4d1b-9cf7-9fa802976794

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_a3.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousBlkOneVal
import Definitions.hex_7a.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComapUNAndMapSM
import Definitions.hex_7e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintEqOfLe
import Definitions.hex_b7.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlocksOfUpper
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumParabolicQuotientFubini
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviProjectionMaximalCompact
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Theorems.hex_6d.hex_34.Thm_GlobalTheory_CompanionTheory_IntDec_finite_of_image
import Theorems.hex_cc.hex_9f.Thm_GlobalTheory_CompanionTheory_IntDec_relIndex_eq_card
import Theorems.hex_b9.hex_85.Thm_GlobalTheory_CompanionTheory_IntDec_sum_mul_mem
import Theorems.hex_ea.hex_0e.Thm_GlobalTheory_CompanionTheory_IntDec_finsum_fibre
import Theorems.hex_dd.hex_79.Thm_GlobalTheory_CompanionTheory_IntDec_finite_mk_support
import Theorems.hex_cd.hex_23.Thm_GlobalTheory_CompanionTheory_IntDec_blk_zero_eq_dgM
import Theorems.hex_60.hex_64.Thm_GlobalTheory_CompanionTheory_IntDec_blk_add
import Theorems.hex_9b.hex_83.Thm_GlobalTheory_CompanionTheory_IntDec_iwasawa_sum
import Theorems.hex_16.hex_72.Thm_GlobalTheory_CompanionTheory_IntDec_finite_lev
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_e1.hex_84.Thm_GlobalTheory_BCT_CtLevel_blk_mul_dgM
import Theorems.hex_79.hex_d1.Thm_GlobalTheory_BCT_CtLevel_exists_ne_zero_of_hint_ne_zero
import Theorems.hex_ae.hex_57.Thm_GlobalTheory_BCT_HintInv_hint_intMat_mul_mul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_a0.hex_c7.Thm_GlobalTheory_CompanionTheory_HintLevel_hint_eq_level
import Theorems.hex_56.hex_81.Thm_GlobalTheory_CompanionTheory_HintSmaller_hint_eq_of_le
import Theorems.hex_7c.hex_59.Thm_GlobalTheory_CompanionTheory_LeviInt_comap_uN_and_map_sM
import Theorems.hex_83.hex_7c.Thm_GlobalTheory_CompanionTheory_UnipLevel_unip_level
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_a3.hex_bc.Thm_GlobalTheory_LGrp_Zonal_card_ne_zero
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_e8.Thm_GlobalTheory_LeviFubini_levH_mem_KGL_of_mem
import Theorems.hex_d9.hex_be.Thm_GlobalTheory_LeviFubini_levH_sM
import Theorems.hex_ad.hex_7b.Thm_GlobalTheory_LocGL_levelZeroMap_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.levelZeroMap_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntDec
namespace GlobalTheory.CompanionTheory.IntDec
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (h : a + b = n) (w : Pl E) (K' : Subgroup (GLw n w)), IsOpen (K' : Set (GLw n w)) → K' ≤ GlobalTheory.LFun.KGL w n → (∀ k ∈ GlobalTheory.LFun.KGL w n, ∀ k' ∈ K', k * k' * k⁻¹ ∈ K') → ∀ X : Finset (GLw n w), (∀ x ∈ X, x ∈ GlobalTheory.LFun.KGL w n) → (∀ k ∈ GlobalTheory.LFun.KGL w n, ∃! x ∈ X, x⁻¹ * k ∈ K') → ∀ φ : GLw n w → ℂ, (∀ g, ∀ k ∈ K', φ (g * k) = φ g) → HasCompactSupport φ → hint (GlobalTheory.LFun.KGL w n) φ = ((X.card : ℂ))⁻¹ * ∑ y ∈ X, hint ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) fun m => hint (intMat a b w) fun Y => φ (blk h w m (Multiplicative.toAdd Y) * y) := by
  intro E _ _ _ n a b h w K' hK'o hK'K hnorm X hX hu φ hφ hφc
  have hφS : K' ≤ rStab φ := fun k hk g => hφ g k hk
  have hKo : IsOpen (GlobalTheory.LFun.KGL w n : Set (GLw n w)) := Subgroup.isOpen_mono hK'K hK'o
  have hZ' := finite_mk_support K' hK'o φ hφc
  have hZ := finite_mk_support (GlobalTheory.LFun.KGL w n) hKo φ hφc
  have hfin0 : {q : GLw n w ⧸ K' | φ q.out ≠ 0}.Finite :=
    hZ'.subset fun q hq => ⟨q.out, hq, QuotientGroup.out_eq' q⟩
  let Ψ : GLw n w → ℂ := fun g => ∑ y ∈ X, φ (g * y)
  have hΨ : GlobalTheory.LFun.KGL w n ≤ rStab Ψ := fun k hk g => sum_mul_mem X hX hu φ hφS g k hk
  have hfinΨ : {p : GLw n w ⧸ GlobalTheory.LFun.KGL w n | Ψ p.out ≠ 0}.Finite := by
    refine hZ.subset fun p hp => ?_
    obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    refine ⟨p.out * y, hy0, ?_⟩
    rw [QuotientGroup.mk_mul_of_mem _ (hX y hy)]
    exact QuotientGroup.out_eq' p
  have hcard := relIndex_eq_card X hX hu
  have hcard0 : K'.relIndex (GlobalTheory.LFun.KGL w n) ≠ 0 := by
    obtain ⟨x, ⟨hx, -⟩, -⟩ := hu 1 (one_mem _)
    rw [hcard]
    exact Finset.card_ne_zero.2 ⟨x, hx⟩
  have hLHS : hint (GlobalTheory.LFun.KGL w n) φ =
      ((X.card : ℂ))⁻¹ * ∑ᶠ p : GLw n w ⧸ GlobalTheory.LFun.KGL w n, Ψ p.out := by
    rw [GlobalTheory.CompanionTheory.HintSmaller.hint_eq_of_le _ K' φ hK'K hφS hcard0 hfin0, hcard,
      finsum_fibre hK'K X hX hu φ hφS hfin0]
  obtain ⟨hN, hM⟩ := GlobalTheory.CompanionTheory.LeviInt.comap_uN_and_map_sM E a b n h w
  obtain ⟨hLle, hLfin⟩ := GlobalTheory.CompanionTheory.UnipLevel.unip_level E a b n h w K' hK'o hK'K
  generalize hLdef : (K'.subgroupOf (GlobalTheory.LeviFubini.parB h w)).comap (GlobalTheory.LeviFubini.uN h w) = L at hLle hLfin
  have hLmem : ∀ Z ∈ L, blk h w 1 (Multiplicative.toAdd Z) ∈ K' := by
    intro Z hZ
    rw [← hLdef] at hZ
    exact hZ
  have hmemL : ∀ Z, blk h w 1 (Multiplicative.toAdd Z) ∈ K' → Z ∈ L := by
    intro Z hZ
    rw [← hLdef]
    exact hZ
  have hLinv : ∀ y ∈ X, ∀ m, L ≤ rStab (fun Y => φ (blk h w m (Multiplicative.toAdd Y) * y)) := by
    intro y hy m Z hZ Y
    show φ (blk h w m (Multiplicative.toAdd (Y * Z)) * y) = φ (blk h w m (Multiplicative.toAdd Y) * y)
    rw [toAdd_mul, blk_add]
    have e : blk h w m (Multiplicative.toAdd Y) * blk h w 1 (Multiplicative.toAdd Z) * y =
        blk h w m (Multiplicative.toAdd Y) * y * (y⁻¹ * blk h w 1 (Multiplicative.toAdd Z) * y) := by group
    rw [e]
    exact hφ _ _ (by simpa using hnorm y⁻¹ (inv_mem (hX y hy)) _ (hLmem Z hZ))
  have hLΨ : ∀ m, L ≤ rStab (fun Y => Ψ (blk h w m (Multiplicative.toAdd Y))) := by
    intro m Z hZ Y
    exact Finset.sum_congr rfl fun y hy => hLinv y hy m hZ Y
  have hNfin : ∀ m, ∀ y ∈ X, (Function.support fun q : Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E)) ⧸ L =>
      φ (blk h w m (Multiplicative.toAdd q.out) * y)).Finite := by
    intro m y hy
    refine Set.Finite.of_injOn (f := fun q : Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E)) ⧸ L =>
      (QuotientGroup.mk (blk h w m (Multiplicative.toAdd q.out) * y) : GLw n w ⧸ K')) ?_ ?_ hZ'
    · intro q hq
      exact ⟨_, hq, rfl⟩
    · intro q _ q' _ hqq
      have h1 := QuotientGroup.eq.1 hqq
      have e0 : blk h w m (Multiplicative.toAdd q.out) * blk h w 1 (Multiplicative.toAdd (q.out⁻¹ * q'.out)) =
          blk h w m (Multiplicative.toAdd q'.out) := by
        rw [← blk_add]
        congr 1
        simp
      rw [← e0] at h1
      have h2 := hnorm y (hX y hy) _ h1
      have e1 : y * ((blk h w m (Multiplicative.toAdd q.out) * y)⁻¹ * (blk h w m (Multiplicative.toAdd q.out) *
          blk h w 1 (Multiplicative.toAdd (q.out⁻¹ * q'.out)) * y)) * y⁻¹ =
          blk h w 1 (Multiplicative.toAdd (q.out⁻¹ * q'.out)) := by group
      rw [e1] at h2
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      exact QuotientGroup.eq.2 (hmemL _ h2)
  have hNsum : ∀ m, ∑ y ∈ X, hint (intMat a b w) (fun Y => φ (blk h w m (Multiplicative.toAdd Y) * y)) =
      hint (intMat a b w) (fun Y => Ψ (blk h w m (Multiplicative.toAdd Y))) := by
    intro m
    rw [GlobalTheory.CompanionTheory.HintLevel.hint_eq_level _ (intMat a b w) L _ hLle (hLΨ m) hLfin,
      Finset.sum_congr rfl fun y hy =>
        GlobalTheory.CompanionTheory.HintLevel.hint_eq_level _ (intMat a b w) L _ hLle (hLinv y hy m) hLfin, ← Finset.mul_sum]
    congr 1
    exact (finsum_sum_comm X _ fun y hy => hNfin m y hy).symm
  have hdiag : ∀ c ∈ (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b), blk h w c 0 ∈ GlobalTheory.LFun.KGL w n := by
    intro c hc
    exact hM ⟨c, hc, rfl⟩
  have hNK : ∀ Z ∈ intMat a b w, blk h w 1 (Multiplicative.toAdd Z) ∈ GlobalTheory.LFun.KGL w n := by
    intro Z hZ
    rw [← hN] at hZ
    exact hZ
  have hNΨ : ∀ m, intMat a b w ≤ rStab (fun Y => Ψ (blk h w m (Multiplicative.toAdd Y))) := by
    intro m Z hZ Y
    show Ψ (blk h w m (Multiplicative.toAdd (Y * Z))) = Ψ (blk h w m (Multiplicative.toAdd Y))
    rw [toAdd_mul, blk_add]
    exact hΨ (hNK Z hZ) _
  let f : GLw a w × GLw b w →* GLw n w := (GlobalTheory.LeviFubini.parB h w).subtype.comp (GlobalTheory.LeviFubini.sM h w)
  have hf : ∀ c, f c = blk h w c 0 := fun c => rfl
  have hSMK : K'.comap f ≤ (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b) := by
    intro c hc
    have h1 := GlobalTheory.LeviFubini.levH_mem_KGL_of_mem E a b n h w (GlobalTheory.LeviFubini.sM h w c) (hK'K hc)
    rw [GlobalTheory.LeviFubini.levH_sM] at h1
    exact Subgroup.mem_prod.2 h1
  have hSMfin : (K'.comap f).relIndex ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) ≠ 0 := by
    rw [Subgroup.relIndex_comap]
    intro h0
    refine hcard0 (Subgroup.relIndex_eq_zero_of_le_right ?_ h0)
    rintro _ ⟨c, hc, rfl⟩
    exact hdiag c hc
  have hFinv : ∀ y ∈ X, K'.comap f ≤ rStab (fun m =>
      hint (intMat a b w) (fun Y => φ (blk h w m (Multiplicative.toAdd Y) * y))) := by
    intro y hy c hc m
    have hcK := Subgroup.mem_prod.1 (hSMK hc)
    have hd : CtLevel.dgM h w c ∈ K' := by
      rw [← blk_zero_eq_dgM]
      exact hc
    have e : (fun Y => φ (blk h w (m * c) (Multiplicative.toAdd Y) * y)) = fun Y =>
        (fun Z => φ (blk h w m (Multiplicative.toAdd Z) * y))
          (Multiplicative.ofAdd (c.1.val * Multiplicative.toAdd Y * (c.2⁻¹).val)) := by
      funext Y
      rw [(CtLevel.blk_mul_dgM E a b n h w m c _).2]
      have e2 : blk h w m (c.1.val * Multiplicative.toAdd Y * (c.2⁻¹).val) * CtLevel.dgM h w c * y =
          blk h w m (c.1.val * Multiplicative.toAdd Y * (c.2⁻¹).val) * y * (y⁻¹ * CtLevel.dgM h w c * y) := by group
      rw [e2]
      exact hφ _ _ (by simpa using hnorm y⁻¹ (inv_mem (hX y hy)) _ hd)
    have hh := HintInv.hint_intMat_mul_mul E a b w (fun Z => φ (blk h w m (Multiplicative.toAdd Z) * y))
      c.1 c.2⁻¹ hcK.1 (inv_mem hcK.2)
    show hint (intMat a b w) (fun Y => φ (blk h w (m * c) (Multiplicative.toAdd Y) * y)) =
      hint (intMat a b w) (fun Y => φ (blk h w m (Multiplicative.toAdd Y) * y))
    rw [e]
    exact hh
  have hTinv : (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b) ≤ rStab (fun m =>
      hint (intMat a b w) (fun Y => Ψ (blk h w m (Multiplicative.toAdd Y)))) := by
    intro c hc m
    have hcK := Subgroup.mem_prod.1 hc
    have hd : CtLevel.dgM h w c ∈ GlobalTheory.LFun.KGL w n := by
      rw [← blk_zero_eq_dgM]
      exact hdiag c hc
    have e : (fun Y => Ψ (blk h w (m * c) (Multiplicative.toAdd Y))) = fun Y =>
        (fun Z => Ψ (blk h w m (Multiplicative.toAdd Z)))
          (Multiplicative.ofAdd (c.1.val * Multiplicative.toAdd Y * (c.2⁻¹).val)) := by
      funext Y
      rw [(CtLevel.blk_mul_dgM E a b n h w m c _).2]
      exact hΨ hd _
    have hh := HintInv.hint_intMat_mul_mul E a b w (fun Z => Ψ (blk h w m (Multiplicative.toAdd Z)))
      c.1 c.2⁻¹ hcK.1 (inv_mem hcK.2)
    show hint (intMat a b w) (fun Y => Ψ (blk h w (m * c) (Multiplicative.toAdd Y))) =
      hint (intMat a b w) (fun Y => Ψ (blk h w m (Multiplicative.toAdd Y)))
    rw [e]
    exact hh
  have hFfin : ∀ y ∈ X, (Function.support fun q : (GLw a w × GLw b w) ⧸ K'.comap f =>
      hint (intMat a b w) (fun Y => φ (blk h w q.out (Multiplicative.toAdd Y) * y))).Finite := by
    intro y hy
    refine finite_of_image hSMK hSMfin _ (finite_lev h w _ hZ _ ?_)
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨Y, hY⟩ := CtLevel.exists_ne_zero_of_hint_ne_zero _ _ hq
    refine ⟨q.out, Multiplicative.toAdd Y, rfl, blk h w q.out (Multiplicative.toAdd Y) * y, hY, ?_⟩
    exact QuotientGroup.mk_mul_of_mem _ (hX y hy)
  have hself : ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)).relIndex
      ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) ≠ 0 := by
    rw [Subgroup.relIndex_self]
    exact one_ne_zero
  have hselfN : (intMat a b w).relIndex (intMat a b w) ≠ 0 := by
    rw [Subgroup.relIndex_self]
    exact one_ne_zero
  have hR : ∑ y ∈ X, hint ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) (fun m =>
      hint (intMat a b w) (fun Y => φ (blk h w m (Multiplicative.toAdd Y) * y))) =
      ∑ᶠ p : GLw n w ⧸ GlobalTheory.LFun.KGL w n, Ψ p.out := by
    rw [Finset.sum_congr rfl fun y hy =>
        GlobalTheory.CompanionTheory.HintLevel.hint_eq_level _ _ (K'.comap f) _ hSMK (hFinv y hy) hSMfin, ← Finset.mul_sum,
      ← finsum_sum_comm X _ hFfin]
    simp only [hNsum]
    rw [← GlobalTheory.CompanionTheory.HintLevel.hint_eq_level _ _ (K'.comap f) _ hSMK (hSMK.trans hTinv) hSMfin,
      GlobalTheory.CompanionTheory.HintLevel.hint_eq_level _ _ _ _ le_rfl hTinv hself, Subgroup.relIndex_self, Nat.cast_one, inv_one,
      one_mul, iwasawa_sum h w Ψ hΨ hfinΨ]
    refine finsum_congr fun c => ?_
    rw [GlobalTheory.CompanionTheory.HintLevel.hint_eq_level _ _ _ _ le_rfl (hNΨ c.out) hselfN, Subgroup.relIndex_self, Nat.cast_one,
      inv_one, one_mul]
  rw [hLHS, hR]
end GlobalTheory.CompanionTheory.IntDec
