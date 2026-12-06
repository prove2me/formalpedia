-- Prove2me | solution 1 for UpperTheory.Gal.ClosedPhiFromClosedTrace.coreU_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:54.481964+00:00
-- url     : https://prove2.me/submissions/e745ae57-187a-4fcb-b5fb-fc370229c505

import Mathlib
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusSectionAcrisBreuilKisin
import Definitions.hex_8b.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_IntBasisAlt
import Definitions.hex_09.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_CoreUHolds
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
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
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_95.hex_1a.Thm_GlobalTheory_CrisSec_T_zero
import Theorems.hex_2c.hex_7b.Thm_GlobalTheory_CrisSec_haus
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CrisSec.T_zero
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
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
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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


section
namespace UpperTheory.Gal.ClosedPhiFromClosedTrace
open GlobalTheory.CrisSec Matrix
private theorem matrix_map_smul' {R : Type} [CommRing R] {d : ℕ} (φ : R →+* R) (c : R)
    (X : Matrix (Fin d) (Fin d) R) : (c • X).map φ = φ c • X.map φ := by
  ext i j
  simp [Matrix.map_apply]
private theorem eq_zero_of_pow_mul_eq_zero_of_nonzerodivisor {R : Type} [CommRing R] (L : R) (hL : ∀ x : R, L * x = 0 → x = 0) :
    ∀ (m : ℕ) (x : R), L ^ m * x = 0 → x = 0 := by
  intro m
  induction m with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    apply ih
    apply hL
    rw [pow_succ] at hx
    linear_combination hx
private theorem matrix_eq_of_smul_eq_nonzerodivisor {R : Type} [CommRing R] {d : ℕ} (s : R) (hs : ∀ x : R, s * x = 0 → x = 0)
    (X Y : Matrix (Fin d) (Fin d) R) (h : s • X = s • Y) : X = Y := by
  ext i j
  have h1 : s * X i j = s * Y i j := by
    have := congrArg (fun M : Matrix (Fin d) (Fin d) R => M i j) h
    simpa [Matrix.smul_apply] using this
  exact sub_eq_zero.mp (hs _ (by rw [mul_sub, h1, sub_self]))
private theorem lau_mem_iff_vecL_mem {R : Type} [CommRing R] (L x : R) (m : ℕ) :
    x ∈ (Ideal.span {L}) ^ m • (⊤ : Submodule R R) ↔ L ^ m ∣ x := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
private theorem matrix_eq_zero_of_adic_divisible {R : Type} [CommRing R] {d : ℕ} (L : R) (hc : IsAdicComplete (Ideal.span {L}) R)
    (X : Matrix (Fin d) (Fin d) R) (h : ∀ m : ℕ, ∃ Z : Matrix (Fin d) (Fin d) R, X = L ^ m • Z) : X = 0 := by
  ext i j
  show X i j = 0
  apply hc.toIsHausdorff.haus
  intro m
  rw [SModEq.sub_mem, sub_zero, lau_mem_iff_vecL_mem]
  obtain ⟨Z, hZ⟩ := h m
  exact ⟨Z i j, by rw [hZ]; simp [Matrix.smul_apply]⟩
private theorem exists_matrix_limit_adic_series {R : Type} [CommRing R] {d : ℕ} (L : R) (hc : IsAdicComplete (Ideal.span {L}) R)
    (y : ℕ → Matrix (Fin d) (Fin d) R) :
    ∃ T : Matrix (Fin d) (Fin d) R, ∀ m : ℕ, ∃ Z : Matrix (Fin d) (Fin d) R,
      T - ∑ k ∈ Finset.range m, L ^ k • y k = L ^ m • Z := by
  have key : ∀ i j, ∃ t : R, ∀ m : ℕ, L ^ m ∣ t - ∑ k ∈ Finset.range m, L ^ k * y k i j := by
    intro i j
    obtain ⟨t, ht⟩ := hc.toIsPrecomplete.prec (f := fun m => ∑ k ∈ Finset.range m, L ^ k * y k i j)
      (by
        intro m n hmn
        rw [SModEq.sub_mem, lau_mem_iff_vecL_mem, ← Finset.sum_range_add_sum_Ico _ hmn, sub_add_cancel_left,
          dvd_neg]
        apply Finset.dvd_sum
        intro k hk
        exact (pow_dvd_pow L (Finset.mem_Ico.mp hk).1).mul_right _)
    refine ⟨t, fun m => ?_⟩
    have := ht m
    rw [SModEq.sub_mem, lau_mem_iff_vecL_mem] at this
    exact dvd_sub_comm.mp this
  choose t ht using key
  refine ⟨Matrix.of t, fun m => ?_⟩
  have hz : ∀ i j, ∃ z : R, t i j - ∑ k ∈ Finset.range m, L ^ k * y k i j = L ^ m * z :=
    fun i j => ht i j m
  choose z hz using hz
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact hz i j
private theorem matrix_mul_comm_of_mul_eq_smul_one {R : Type} [CommRing R] {d : ℕ} (c : R) (hc : ∀ x : R, c * x = 0 → x = 0)
    (X Y : Matrix (Fin d) (Fin d) R) (h : X * Y = c • 1) : Y * X = c • 1 := by
  have hdet : X.det * Y.det = c ^ d := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hX : ∀ x : R, X.det * x = 0 → x = 0 := by
    intro x hx
    apply eq_zero_of_pow_mul_eq_zero_of_nonzerodivisor c hc d
    rw [← hdet, mul_comm X.det, mul_assoc, hx, mul_zero]
  apply matrix_eq_of_smul_eq_nonzerodivisor X.det hX
  calc X.det • (Y * X) = (X.adjugate * X) * Y * X := by
        rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
    _ = X.adjugate * (X * Y) * X := by simp only [Matrix.mul_assoc]
    _ = X.det • (c • (1 : Matrix (Fin d) (Fin d) R)) := by
        rw [h, Matrix.mul_smul, mul_one, Matrix.smul_mul, Matrix.adjugate_mul, smul_comm]
private theorem exists_matrix_seq_diff_congruence {R : Type} [CommRing R] {d N q : ℕ} (L u : R) (φ : R →+* R)
    (hφL : φ L = L) (hu : φ u = u ^ q) (a b b' Γ : Matrix (Fin d) (Fin d) R)
    (hbb : b * b' = L ^ (2 * N) • 1) (hab : L • (a - b) = u ^ q • Γ)
    (P : ℕ → Matrix (Fin d) (Fin d) R) (hP0 : P 0 = 1)
    (hPs : ∀ n, P (n + 1) = a * (P n).map φ * b') :
    ∀ n, ∃ M : Matrix (Fin d) (Fin d) R,
      L • (P (n + 1) - L ^ (2 * N) • P n) = u ^ (q ^ (n + 1)) • M := by
  intro n
  induction n with
  | zero =>
    refine ⟨Γ * b', ?_⟩
    rw [hPs, hP0, Matrix.map_one _ (map_zero φ) (map_one φ), mul_one, ← hbb, ← Matrix.sub_mul,
      ← Matrix.smul_mul, hab, Matrix.smul_mul]
    simp
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨a * M.map φ * b', ?_⟩
    rw [show P (k + 1 + 1) - L ^ (2 * N) • P (k + 1)
        = a * (P (k + 1)).map φ * b' - L ^ (2 * N) • (a * (P k).map φ * b') by
          rw [← hPs k, ← hPs (k + 1)]]
    have e : L • (a * (P (k + 1)).map φ * b' - L ^ (2 * N) • (a * (P k).map φ * b'))
        = a * (L • (P (k + 1) - L ^ (2 * N) • P k)).map φ * b' := by
      rw [matrix_map_smul', Matrix.map_sub _ (fun x y => map_sub φ x y), matrix_map_smul', map_pow, hφL]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    rw [e, hM, matrix_map_smul', map_pow, hu, ← pow_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    ring
private theorem exists_matrix_pow_sub_mod_u {R : Type} [CommRing R] {d N q : ℕ} (L u : R) (hq : 0 < q)
    (P : ℕ → Matrix (Fin d) (Fin d) R) (hP0 : P 0 = 1)
    (hD : ∀ n, ∃ M : Matrix (Fin d) (Fin d) R,
      L • (P (n + 1) - L ^ (2 * N) • P n) = u ^ (q ^ (n + 1)) • M) :
    ∀ n, ∃ Y : Matrix (Fin d) (Fin d) R, L ^ n • (P n - L ^ (2 * N * n) • 1) = u • Y := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp [hP0]⟩
  | succ k ih =>
    obtain ⟨Y, hY⟩ := ih
    obtain ⟨M, hM⟩ := hD k
    have he : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq
    have hu' : u ^ (q ^ (k + 1)) = u * u ^ (q ^ (k + 1) - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    refine ⟨L ^ k • u ^ (q ^ (k + 1) - 1) • M + L ^ (2 * N + 1) • Y, ?_⟩
    have hsplit : P (k + 1) - L ^ (2 * N * (k + 1)) • 1
        = (P (k + 1) - L ^ (2 * N) • P k) + L ^ (2 * N) • (P k - L ^ (2 * N * k) • 1) := by
      rw [smul_sub, smul_smul, ← pow_add, show 2 * N + 2 * N * k = 2 * N * (k + 1) by ring]
      abel
    have h2 : L ^ (k + 1) • L ^ (2 * N) • (P k - L ^ (2 * N * k) • 1)
        = L ^ (2 * N + 1) • (L ^ k • (P k - L ^ (2 * N * k) • 1)) := by
      simp only [smul_smul]
      congr 1
      ring
    rw [hsplit, smul_add, h2, hY, pow_succ, mul_smul, hM, hu']
    simp only [smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring
private theorem matrix_seq_diff_divisible_of_le {R : Type} [CommRing R] {d N q n₀ : ℕ} (L u : R) (hq : 0 < q)
    (hL : ∀ x : R, L * x = 0 → x = 0)
    (hdiv : ∀ n, n₀ ≤ n → L ^ ((2 * N + 1) * (n + 1) + 1) ∣ u ^ (q ^ (n + 1) - 1))
    (P : ℕ → Matrix (Fin d) (Fin d) R)
    (hD : ∀ n, ∃ M : Matrix (Fin d) (Fin d) R,
      L • (P (n + 1) - L ^ (2 * N) • P n) = u ^ (q ^ (n + 1)) • M) :
    ∀ n, n₀ ≤ n → ∃ C : Matrix (Fin d) (Fin d) R,
      P (n + 1) - L ^ (2 * N) • P n = L ^ ((2 * N + 1) * (n + 1)) • u • C := by
  intro n hn
  obtain ⟨M, hM⟩ := hD n
  obtain ⟨w, hw⟩ := hdiv n hn
  have he : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ hq
  have hu' : u ^ (q ^ (n + 1)) = u * u ^ (q ^ (n + 1) - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨w • M, ?_⟩
  apply matrix_eq_of_smul_eq_nonzerodivisor L hL
  rw [hM, hu', hw]
  simp only [smul_smul]
  congr 1
  ring
private theorem exists_limit_matrix_seq_congruent {R : Type} [CommRing R] {d N n₀ : ℕ} (L u : R)
    (hc : IsAdicComplete (Ideal.span {L}) R)
    (P : ℕ → Matrix (Fin d) (Fin d) R)
    (hBig : ∀ n, n₀ ≤ n → ∃ C : Matrix (Fin d) (Fin d) R,
      P (n + 1) - L ^ (2 * N) • P n = L ^ ((2 * N + 1) * (n + 1)) • u • C)
    (hMod : ∀ n, ∃ Y : Matrix (Fin d) (Fin d) R, L ^ n • (P n - L ^ (2 * N * n) • 1) = u • Y) :
    ∃ (S : Matrix (Fin d) (Fin d) R) (Sq : ℕ → Matrix (Fin d) (Fin d) R),
      (∀ m, P (n₀ + m) = L ^ (2 * N * m) • Sq m) ∧
      (∀ m, ∃ Z : Matrix (Fin d) (Fin d) R, S - Sq m = L ^ m • Z) ∧
      ∃ Y : Matrix (Fin d) (Fin d) R, L ^ n₀ • (S - L ^ (2 * N * n₀) • 1) = u • Y := by
  have hC : ∀ m, ∃ C : Matrix (Fin d) (Fin d) R,
      P (n₀ + m + 1) - L ^ (2 * N) • P (n₀ + m) = L ^ ((2 * N + 1) * (n₀ + m + 1)) • u • C :=
    fun m => hBig (n₀ + m) (by omega)
  choose C hC using hC
  obtain ⟨T, hT⟩ := exists_matrix_limit_adic_series L hc (fun j => L ^ (n₀ + 2 * N * n₀ + 1) • C j)
  refine ⟨P n₀ + u • T,
    fun m => P n₀ + u • ∑ j ∈ Finset.range m, L ^ j • L ^ (n₀ + 2 * N * n₀ + 1) • C j, ?_, ?_, ?_⟩
  · intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : P (n₀ + (m + 1))
          = (P (n₀ + m + 1) - L ^ (2 * N) • P (n₀ + m)) + L ^ (2 * N) • P (n₀ + m) := by
        rw [sub_add_cancel]
        rfl
      beta_reduce at ih ⊢
      rw [hsplit, hC m, ih, Finset.sum_range_succ, smul_add u, ← add_assoc]
      generalize P n₀ + u • ∑ j ∈ Finset.range m, L ^ j • L ^ (n₀ + 2 * N * n₀ + 1) • C j = X
      simp only [smul_add, smul_smul]
      rw [add_comm]
      congr 1
      · congr 1
        ring
      · congr 1
        ring
  · intro m
    obtain ⟨Z, hZ⟩ := hT m
    refine ⟨u • Z, ?_⟩
    beta_reduce
    rw [add_sub_add_left_eq_sub, ← smul_sub, hZ, smul_comm]
  · obtain ⟨Y, hY⟩ := hMod n₀
    refine ⟨Y + L ^ n₀ • T, ?_⟩
    rw [add_sub_right_comm, smul_add, hY, smul_add, smul_comm]
end UpperTheory.Gal.ClosedPhiFromClosedTrace
end

set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.ClosedPhiFromClosedTrace
open GlobalTheory.CrisSec Matrix
namespace UpperTheory.Gal.ClosedPhiFromClosedTrace
theorem _root_.solution : CoreU := by
  intro R _ d l q N hl hc φ u hu hq α α' β β' Γ hαα hββ hΓ n₀ hdiv
  have hφL : φ (l : R) = l := map_natCast φ l
  have hβ'β : β' * β = (l : R) ^ (2 * N) • 1 :=
    matrix_mul_comm_of_mul_eq_smul_one _ (fun x hx => eq_zero_of_pow_mul_eq_zero_of_nonzerodivisor _ hl _ x hx) β β' hββ
  obtain ⟨P, hP0, hPs⟩ : ∃ P : ℕ → Matrix (Fin d) (Fin d) R,
      P 0 = 1 ∧ ∀ n, P (n + 1) = α * (P n).map φ * β' :=
    ⟨fun n => Nat.rec 1 (fun _ X => α * X.map φ * β') n, rfl, fun _ => rfl⟩
  obtain ⟨P', hP'0, hP's⟩ : ∃ P : ℕ → Matrix (Fin d) (Fin d) R,
      P 0 = 1 ∧ ∀ n, P (n + 1) = β * (P n).map φ * α' :=
    ⟨fun n => Nat.rec 1 (fun _ X => β * X.map φ * α') n, rfl, fun _ => rfl⟩
  have hΓ' : (l : R) • (β - α) = u ^ q • (-Γ) := by
    rw [smul_neg, ← hΓ, ← smul_neg, neg_sub]
  have hD := exists_matrix_seq_diff_congruence _ u φ hφL hu α β β' Γ hββ hΓ P hP0 hPs
  have hD' := exists_matrix_seq_diff_congruence _ u φ hφL hu β α α' (-Γ) hαα hΓ' P' hP'0 hP's
  obtain ⟨S, Sq, hSq, hSl, hSu⟩ :=
    exists_limit_matrix_seq_congruent _ u hc P (matrix_seq_diff_divisible_of_le _ u hq hl hdiv P hD) (exists_matrix_pow_sub_mod_u _ u hq P hP0 hD)
  obtain ⟨S', Sq', hSq', hSl', hSu'⟩ :=
    exists_limit_matrix_seq_congruent _ u hc P' (matrix_seq_diff_divisible_of_le _ u hq hl hdiv P' hD') (exists_matrix_pow_sub_mod_u _ u hq P' hP'0 hD')
  have hPP : ∀ n, P n * P' n = (l : R) ^ (4 * N * n) • 1 := by
    intro n
    induction n with
    | zero => simp [hP0, hP'0]
    | succ k ih =>
      rw [hPs, hP's]
      calc α * (P k).map φ * β' * (β * (P' k).map φ * α')
          = α * ((P k).map φ * (β' * β) * (P' k).map φ) * α' := by
            simp only [Matrix.mul_assoc]
        _ = (l : R) ^ (2 * N) • (α * (P k * P' k).map φ * α') := by
            rw [hβ'β]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.map_mul,
              Matrix.mul_assoc]
        _ = (l : R) ^ (4 * N * (k + 1)) • 1 := by
            rw [ih, matrix_map_smul', map_pow, hφL, Matrix.map_one _ (map_zero φ) (map_one φ),
              Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hαα, smul_smul, smul_smul,
              ← pow_add, ← pow_add]
            congr 2
            ring
  have hSS0 : ∀ m, Sq m * Sq' m = (l : R) ^ (4 * N * n₀) • 1 := by
    intro m
    apply matrix_eq_of_smul_eq_nonzerodivisor ((l : R) ^ (4 * N * m)) (eq_zero_of_pow_mul_eq_zero_of_nonzerodivisor _ hl _)
    rw [smul_smul, ← pow_add, show 4 * N * m + 4 * N * n₀ = 4 * N * (n₀ + m) by ring, ← hPP,
      hSq, hSq', smul_mul_smul_comm, ← pow_add, show 2 * N * m + 2 * N * m = 4 * N * m by ring]
  have hSS : S * S' = (l : R) ^ (4 * N * n₀) • 1 := by
    have h0 := matrix_eq_zero_of_adic_divisible _ hc (S * S' - (l : R) ^ (4 * N * n₀) • 1) (fun m => by
      obtain ⟨Z, hZ⟩ := hSl m
      obtain ⟨Z', hZ'⟩ := hSl' m
      refine ⟨Sq m * Z' + Z * Sq' m + (l : R) ^ m • (Z * Z'), ?_⟩
      have e1 : S = Sq m + (l : R) ^ m • Z := by rw [← hZ]; abel
      have e2 : S' = Sq' m + (l : R) ^ m • Z' := by rw [← hZ']; abel
      rw [← hSS0 m, e1, e2]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      abel)
    exact sub_eq_zero.mp h0
  have hstep : ∀ m, Sq (m + 1) * β = α * (Sq m).map φ := by
    intro m
    apply matrix_eq_of_smul_eq_nonzerodivisor ((l : R) ^ (2 * N * (m + 1))) (eq_zero_of_pow_mul_eq_zero_of_nonzerodivisor _ hl _)
    rw [← Matrix.smul_mul, ← hSq, show n₀ + (m + 1) = n₀ + m + 1 from rfl, hPs, Matrix.mul_assoc,
      hβ'β, Matrix.mul_smul, Matrix.mul_one, hSq, matrix_map_smul', map_pow, hφL, Matrix.mul_smul,
      smul_smul, ← pow_add]
    congr 2
    ring
  have hint : S * β = α * S.map φ := by
    have h0 := matrix_eq_zero_of_adic_divisible _ hc (S * β - α * S.map φ) (fun m => by
      obtain ⟨Z0, h0⟩ := hSl m
      obtain ⟨Z1, h1⟩ := hSl (m + 1)
      refine ⟨(l : R) • (Z1 * β) - α * Z0.map φ, ?_⟩
      have e0 : S = Sq m + (l : R) ^ m • Z0 := by rw [← h0]; abel
      have e1 : S = Sq (m + 1) + (l : R) ^ (m + 1) • Z1 := by rw [← h1]; abel
      calc S * β - α * S.map φ
          = (Sq (m + 1) + (l : R) ^ (m + 1) • Z1) * β - α * (Sq m + (l : R) ^ m • Z0).map φ := by
            rw [← e0, ← e1]
        _ = (l : R) ^ m • ((l : R) • (Z1 * β) - α * Z0.map φ) := by
            rw [Matrix.map_add _ (fun x y => map_add φ x y), matrix_map_smul', map_pow, hφL,
              Matrix.add_mul, Matrix.mul_add, hstep]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, ← pow_succ]
            abel)
    exact sub_eq_zero.mp h0
  refine ⟨(l : R) ^ n₀ • S, (l : R) ^ n₀ • S', ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, hSS, smul_smul, ← pow_add, ← pow_add]
    congr 2
    ring
  · obtain ⟨Y, hY⟩ := hSu
    exact ⟨Y, by rw [← hY, smul_sub, pow_add, mul_smul]⟩
  · obtain ⟨Y, hY⟩ := hSu'
    exact ⟨Y, by rw [← hY, smul_sub, pow_add, mul_smul]⟩
  · rw [Matrix.smul_mul, hint, matrix_map_smul', map_pow, hφL, Matrix.mul_smul]
end UpperTheory.Gal.ClosedPhiFromClosedTrace
