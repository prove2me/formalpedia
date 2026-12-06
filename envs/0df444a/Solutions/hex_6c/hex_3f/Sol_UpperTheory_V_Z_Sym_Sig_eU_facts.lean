-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.eU_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:23:47.431943+00:00
-- url     : https://prove2.me/submissions/579fb4bd-e11c-4f0d-9b18-b6ca454e9567

import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_HodgeTateFromSandwich
import Definitions.hex_01.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_EUInvApply
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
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
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e4.hex_8c.Thm_UpperTheory_V_Hi_GlAx_bd_zero
import Theorems.hex_5c.hex_57.Thm_UpperTheory_V_Hi_GlAx_mem_KO
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_ab.hex_29.Thm_UpperTheory_V_W_UniversalOrdinaryDeterminantRing_P3core_p2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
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
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Z.Sym.Sig
open Classical Loc Glob
section Alg
variable {K : Type} [Field K] {Δ s : K}
private theorem proj_apply (hs : s * s = Δ) (x : Lsq K Δ) : proj hs x = x.re + s * x.im := rfl
private theorem proj_star (hs : s * s = Δ) (x : Lsq K Δ) : proj hs (star x) = proj (neg_sq hs) x := by
  simp [proj_apply]
private theorem proj_alg (hs : s * s = Δ) (a : K) : proj hs (algebraMap K (Lsq K Δ) a) = a := by
  simp [proj_apply]
private theorem proj_ext (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (hs : s * s = Δ) {x y : Lsq K Δ}
    (e1 : proj hs x = proj hs y) (e2 : proj (neg_sq hs) x = proj (neg_sq hs) y) : x = y := by
  rw [proj_apply, proj_apply] at e1 e2
  have a : 2 * x.re = 2 * y.re := by linear_combination e1 + e2
  have b : (2 * s) * x.im = (2 * s) * y.im := by linear_combination e1 - e2
  ext
  · exact mul_left_cancel₀ h2 a
  · exact mul_left_cancel₀ (mul_ne_zero h2 h0) b
private theorem proj_lft (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (hs : s * s = Δ) (a b : K) :
    proj hs (lft s a b) = a := by
  rw [proj_apply]
  show (a + b) / 2 + s * ((a - b) / (2 * s)) = a
  field_simp
  ring
private theorem proj_lft' (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (hs : s * s = Δ) (a b : K) :
    proj (neg_sq hs) (lft s a b) = b := by
  rw [proj_apply]
  show (a + b) / 2 + -s * ((a - b) / (2 * s)) = b
  field_simp
  ring
private theorem eU_val (hs : s * s = Δ) (g : U3 Δ) :
    ((eU hs g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = (g : Matrix (Fin 3) (Fin 3) (Lsq K Δ)).map (proj hs) := rfl
private theorem eU_inv_apply (hs : s * s = Δ) (g : U3 Δ) (i j : Fin 3) :
    (((eU hs g)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) i j =
      proj (neg_sq hs) ((g : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) j i) := by
  rw [← map_inv, eU_val, Matrix.map_apply, ← proj_star]
  rfl
private theorem theta_val (g : U3 Δ) :
    ((theta Δ g : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) = (g : Matrix (Fin 3) (Fin 3) (Lsq K Δ)).map star := rfl
private theorem eU_theta (hs : s * s = Δ) (g : U3 Δ) : eU hs (theta Δ g) = th K 3 (eU hs g) := by
  ext i j
  rw [eU_val, theta_val]
  show _ = ((eU hs g)⁻¹ : GL (Fin 3) K) j i
  rw [eU_inv_apply, Matrix.map_apply, Matrix.map_apply, proj_star]
end Alg
section Alg2
variable {K : Type} [Field K] {Δ s : K}
private theorem proj_star' (hs : s * s = Δ) (x : Lsq K Δ) : proj (neg_sq hs) (star x) = proj hs x := by
  simp [proj_apply]
private theorem eU_inj (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (hs : s * s = Δ) : Function.Injective (eU hs) := by
  intro g g' h
  refine Subtype.ext (Matrix.ext fun i j => proj_ext h2 h0 hs ?_ ?_)
  · have := congrArg (fun x : GL (Fin 3) K => (x : Matrix (Fin 3) (Fin 3) K) i j) h
    simpa only [eU_val, Matrix.map_apply] using this
  · have := congrArg (fun x : GL (Fin 3) K => ((x⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) j i) h
    simpa only [eU_inv_apply] using this
private theorem eU_surj (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (hs : s * s = Δ) : Function.Surjective (eU hs) := by
  intro A
  set B : Matrix (Fin 3) (Fin 3) K := ((A⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) with hB
  let M : Matrix (Fin 3) (Fin 3) (Lsq K Δ) :=
    Matrix.of fun i j => lft s ((A : Matrix (Fin 3) (Fin 3) K) i j) (B j i)
  have p1 : M.map (proj hs) = (A : Matrix (Fin 3) (Fin 3) K) := by
    ext i j
    exact proj_lft h2 h0 hs _ _
  have p2 : M.map (proj (neg_sq hs)) = Bᵀ := by
    ext i j
    exact proj_lft' h2 h0 hs _ _
  have q1 : (star M).map (proj hs) = B := by
    ext i j
    rw [Matrix.map_apply, Matrix.star_apply, proj_star]
    have e := congrFun (congrFun p2 j) i
    simpa only [Matrix.map_apply, Matrix.transpose_apply] using e
  have q2 : (star M).map (proj (neg_sq hs)) = (A : Matrix (Fin 3) (Fin 3) K)ᵀ := by
    ext i j
    rw [Matrix.map_apply, Matrix.star_apply, proj_star']
    have e := congrFun (congrFun p1 j) i
    simpa only [Matrix.map_apply, Matrix.transpose_apply] using e
  have hBA : B * (A : Matrix (Fin 3) (Fin 3) K) = 1 := by
    rw [hB]
    exact A.inv_mul
  have e1 : (star M * M).map (proj hs) = (1 : Matrix (Fin 3) (Fin 3) (Lsq K Δ)).map (proj hs) := by
    rw [Matrix.map_mul, q1, p1, hBA, Matrix.map_one _ (map_zero _) (map_one _)]
  have e2 : (star M * M).map (proj (neg_sq hs)) =
      (1 : Matrix (Fin 3) (Fin 3) (Lsq K Δ)).map (proj (neg_sq hs)) := by
    rw [Matrix.map_mul, q2, p2, ← Matrix.transpose_mul, hBA, Matrix.transpose_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hu : star M * M = 1 := by
    refine Matrix.ext fun i j => ?_
    apply proj_ext h2 h0 hs
    · have e := congrFun (congrFun e1 i) j
      simpa only [Matrix.map_apply] using e
    · have e := congrFun (congrFun e2 i) j
      simpa only [Matrix.map_apply] using e
  refine ⟨⟨M, (Matrix.mem_unitaryGroup_iff').2 hu⟩, ?_⟩
  apply Units.ext
  rw [eU_val]
  exact p1
private theorem hasTau_iff (h2 : (2 : K) ≠ 0) (h0 : s ≠ 0) (hs : s * s = Δ) (δ : U3 Δ) (τ : K) :
    HasTau δ τ ↔ ((eU hs δ * th K 3 (eU hs δ) : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).charpoly =
      (X - 1) * (X ^ 2 - C τ * X + 1) := by
  set N : Matrix (Fin 3) (Fin 3) (Lsq K Δ) := ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) with hN
  set Q : K[X] := (X - 1) * (X ^ 2 - C τ * X + 1) with hQ
  have hQ' : ((X - 1) * (X ^ 2 - C (algebraMap K (Lsq K Δ) τ) * X + 1) : (Lsq K Δ)[X]) =
      Q.map (algebraMap K (Lsq K Δ)) := by
    simp [hQ]
  have hA : ((eU hs δ * th K 3 (eU hs δ) : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = N.map (proj hs) := by
    rw [← eU_theta, ← map_mul, eU_val]
  have htt : theta Δ (theta Δ δ) = δ := by
    apply Subtype.ext
    rw [theta_val, theta_val]
    refine Matrix.ext fun i j => ?_
    show star (star ((δ : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j)) = _
    exact star_star _
  have hθ : (theta Δ δ * δ : U3 Δ) = theta Δ (δ * theta Δ δ) := by
    rw [map_mul, htt]
  have hB : N.map (proj (neg_sq hs)) =
      ((eU hs (theta Δ δ) * eU hs δ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) := by
    rw [← map_mul, eU_val, hθ, theta_val]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, proj_star]
  have h1 : N.charpoly.map (proj hs) =
      ((eU hs δ * th K 3 (eU hs δ) : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).charpoly := by
    rw [hA, Matrix.charpoly_map]
  have h2' : N.charpoly.map (proj (neg_sq hs)) =
      ((eU hs δ * th K 3 (eU hs δ) : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).charpoly := by
    rw [← Matrix.charpoly_map, hB, ← eU_theta, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm]
  show N.charpoly = _ ↔ _
  rw [hQ']
  constructor
  · intro h
    rw [← h1, h, Polynomial.map_map]
    have hc : (proj hs).comp (algebraMap K (Lsq K Δ)) = RingHom.id K := RingHom.ext (proj_alg hs)
    rw [hc, Polynomial.map_id]
  · intro h
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map]
    apply proj_ext h2 h0 hs
    · rw [proj_alg, ← Polynomial.coeff_map, h1, h]
    · rw [proj_alg, ← Polynomial.coeff_map, h2', h]
end Alg2
section Int
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {O : Type} [CommRing O] [Algebra O k] {Δ s : k}
private theorem val_of_int (hO : IsInts k O) {a : k} (h : IsIntegral O a) : valuation k a ≤ 1 := by
  have hv : (valuation k).Integers O :=
    ⟨hO.inj, fun x => (hO.range _).1 ⟨x, rfl⟩, fun x hx => (hO.range x).2 hx⟩
  exact hv.mem_of_integral h
private theorem proj_algO (hs : s * s = Δ) (r : O) : proj hs (algebraMap O (Lsq k Δ) r) = algebraMap O k r := by
  rw [IsScalarTower.algebraMap_apply O k (Lsq k Δ), proj_alg]
private theorem int_proj (hs : s * s = Δ) {x : Lsq k Δ} (h : IsIntegral O x) : IsIntegral O (proj hs x) := by
  have hc : (algebraMap O k).comp (RingHom.id O) = (proj hs).comp (algebraMap O (Lsq k Δ)) :=
    RingHom.ext fun r => (proj_algO hs r).symm
  exact IsIntegral.map_of_comp_eq (RingHom.id O) (proj hs) hc h
private theorem int_of_val (hO : IsInts k O) (h2 : (2 : k) ≠ 0) (h0 : s ≠ 0) (hs : s * s = Δ) {x : Lsq k Δ}
    (e1 : valuation k (proj hs x) ≤ 1) (e2 : valuation k (proj (neg_sq hs) x) ≤ 1) : IsIntegral O x := by
  have hsum : valuation k (proj hs x + proj (neg_sq hs) x) ≤ 1 := (valuation k).map_add_le e1 e2
  have hprod : valuation k (proj hs x * proj (neg_sq hs) x) ≤ 1 := by
    rw [map_mul]
    exact mul_le_one' e1 e2
  obtain ⟨p, hp⟩ := RingHom.mem_range.1 ((hO.range _).2 hsum)
  obtain ⟨q, hq⟩ := RingHom.mem_range.1 ((hO.range _).2 hprod)
  refine ⟨X ^ 2 - C p * X + C q, by monicity!, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [IsScalarTower.algebraMap_apply O k (Lsq k Δ) p, IsScalarTower.algebraMap_apply O k (Lsq k Δ) q, hp, hq]
  apply proj_ext h2 h0 hs
  · simp only [map_add, map_sub, map_mul, map_pow, proj_alg, map_zero]
    ring
  · simp only [map_add, map_sub, map_mul, map_pow, proj_alg, map_zero]
    ring
private theorem comap_KO (hO : IsInts k O) (h2 : (2 : k) ≠ 0) (h0 : s ≠ 0) (hs : s * s = Δ) :
    (KO k (Fin 3)).comap (eU hs) = KU O Δ := by
  ext g
  rw [Subgroup.mem_comap, GlAx.mem_KO, GlAx.bd_zero, GlAx.bd_zero]
  constructor
  · rintro ⟨hA, hB⟩
    have a1 : ∀ i j, valuation k (proj hs ((g : Matrix (Fin 3) (Fin 3) (Lsq k Δ)) i j)) ≤ 1 := fun i j => by
      have e := hA i j
      rw [eU_val, Matrix.map_apply, Valuation.mem_integer_iff] at e
      exact e
    have a2 : ∀ i j, valuation k (proj (neg_sq hs) ((g : Matrix (Fin 3) (Fin 3) (Lsq k Δ)) i j)) ≤ 1 := fun i j => by
      have e := hB j i
      rw [eU_inv_apply, Valuation.mem_integer_iff] at e
      exact e
    show ∀ i j, _ ∧ _
    refine fun i j => ⟨int_of_val hO h2 h0 hs (a1 i j) (a2 i j), int_of_val hO h2 h0 hs ?_ ?_⟩
    · rw [proj_star]
      exact a2 i j
    · rw [proj_star']
      exact a1 i j
  · intro hg
    have hg' : ∀ i j, IsIntegral O ((g : Matrix (Fin 3) (Fin 3) (Lsq k Δ)) i j) ∧
        IsIntegral O (star ((g : Matrix (Fin 3) (Fin 3) (Lsq k Δ)) i j)) := hg
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [eU_val, Matrix.map_apply, Valuation.mem_integer_iff]
      exact val_of_int hO (int_proj hs (hg' i j).1)
    · rw [eU_inv_apply, ← proj_star hs, Valuation.mem_integer_iff]
      exact val_of_int hO (int_proj hs (hg' j i).2)
end Int
end UpperTheory.V.Z.Sym.Sig
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig
open Classical Loc Glob
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution : EU := by
  intro k _ _ _ _ O _ _ hO h2 Δ s hs h0
  exact ⟨⟨eU_inj h2 h0 hs, eU_surj h2 h0 hs⟩, eU_theta hs, comap_KO hO h2 h0 hs, hasTau_iff h2 h0 hs⟩
end UpperTheory.V.Z.Sym.Sig
