-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.modelG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:17:37.239453+00:00
-- url     : https://prove2.me/submissions/8161402a-2bbd-4f2f-9eb5-0a685e59890a

import Definitions.hex_01.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_EUInvApply
import Definitions.hex_39.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_NormalG
import Definitions.hex_76.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_IsIntegralOfEv
import Definitions.hex_56.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_ModelG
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
import Theorems.hex_a9.hex_6d.Thm_Formalism_L2_Col_Deco_N_act
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d5.hex_16.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_comm_U
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_66.hex_d8.Thm_GlobalTheory_SmGL_IsProductIso_cancel
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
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
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_6c.hex_3f.Thm_UpperTheory_V_Z_Sym_Sig_eU_facts
import Theorems.hex_61.hex_84.Thm_UpperTheory_V_Z_Sym_Sig_normalG
import Theorems.hex_ee.hex_02.Thm_UpperTheory_V_Z_Sym_Sig_root_left
import Theorems.hex_78.hex_ee.Thm_UpperTheory_V_Z_Sym_Sig_root_right
import Theorems.hex_d4.hex_e8.Thm_UpperTheory_V_Z_Sym_Sig_roots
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
variable {K : Type} [Field K] {Δ τ : K}
private theorem sigL_mul' (x y : EL Δ τ) : sigL (x * y) = sigL x * sigL y := by
  ext <;> simp [sigL]
private theorem sigL_sigL' (x : EL Δ τ) : sigL (sigL x) = x := by
  ext <;> simp [sigL]
private theorem sigL_ofE' (z : Etau K τ) : sigL (ofE Δ z) = ofE Δ z := by
  ext <;> simp [sigL, ofE]
private theorem semi_semi {d : EL Δ τ} (h : d * sigL d = ofE Δ (QuadraticAlgebra.omega : Etau K τ)) (y : Sp Δ τ) :
    semi d (semi d y) = Am y := by
  simp only [semi, Am, star_star, sigL_mul', sigL_sigL', ← mul_assoc, h]
private theorem semi_tor (d : EL Δ τ) (z : (Etau K τ)ˣ) (y : Sp Δ τ) :
    semi d (tor Δ z y) = tor Δ z (semi d y) := by
  simp only [semi, tor, sigL_mul', sigL_ofE']
  exact Prod.ext rfl (mul_left_comm _ _ _)
private theorem star_mulVec' (M : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) (v : Fin 3 → Lsq K Δ) :
    star (M *ᵥ v) = M.map star *ᵥ star v := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, star_mul']
private theorem mat_ext {V : Type} [AddCommGroup V] [Module (Lsq K Δ) V] (Q : V ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ))
    {M M' : Matrix (Fin 3) (Fin 3) (Lsq K Δ)} (h : ∀ y, M *ᵥ Q y = M' *ᵥ Q y) : M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h (Q.symm v))
variable {c : K} {d m : EL Δ τ} {δ : U3 Δ} {ι : (Etau K τ)ˣ →* U3 Δ} {Q : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)}
private theorem N_act (hd : IsDat c d m) (h : Models c d m δ ι Q) (y : Sp Δ τ) :
    ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) *ᵥ Q y = Q (Am y) := by
  rw [← semi_semi hd.d_norm, h.semi, h.semi, star_mulVec', star_star, Matrix.mulVec_mulVec]
  rfl
private theorem comm_U (h : Models c d m δ ι Q) (t : (Etau K τ)ˣ) : δ * theta Δ (ι t) = ι t * δ := by
  apply Subtype.ext
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, star (Q y) = v := ⟨Q.symm (star v), by simp⟩
  simp only [Matrix.toLin'_apply]
  have e1 : ((δ * theta Δ (ι t) : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) *ᵥ star (Q y) = Q (semi d (tor Δ t y)) := by
    rw [h.semi, h.tor, star_mulVec', Matrix.mulVec_mulVec]
    rfl
  have e2 : ((ι t * δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) *ᵥ star (Q y) = Q (tor Δ t (semi d y)) := by
    rw [h.tor, h.semi, Matrix.mulVec_mulVec]
    rfl
  rw [e1, e2, semi_tor]
private theorem Am_crd (v : Fin 3 → Lsq K Δ) : Am (crd (τ := τ) v) = crd (A0 Δ τ *ᵥ v) := by
  ext <;> simp [Am, crd, A0, ofE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private theorem companion_charpoly_factor : (A0 Δ τ).charpoly = (X - 1) * (X ^ 2 - C (algebraMap K _ τ) * X + 1) := by
  simp [Matrix.charpoly, A0, Matrix.det_fin_three, Matrix.charmatrix_apply, Matrix.diagonal]
  ring
private theorem hasTau_of (hd : IsDat c d m) (h : Models c d m δ ι Q) : HasTau δ τ := by
  set R : (Fin 3 → Lsq K Δ) ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ) := (crd (τ := τ)).trans Q with hR
  let B := LinearMap.toMatrix' (R : (Fin 3 → Lsq K Δ) →ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ))
  let B' := LinearMap.toMatrix' (R.symm : (Fin 3 → Lsq K Δ) →ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ))
  have hB : ∀ v, B *ᵥ v = R v := fun v => by simp [B, LinearMap.toMatrix'_mulVec]
  have hB' : ∀ v, B' *ᵥ v = R.symm v := fun v => by simp [B', LinearMap.toMatrix'_mulVec]
  have h1 : B * B' = 1 := Matrix.toLin'.injective (LinearMap.ext fun v => by
    simp [← Matrix.mulVec_mulVec, hB, hB'])
  have h2 : B' * B = 1 := Matrix.toLin'.injective (LinearMap.ext fun v => by
    simp [← Matrix.mulVec_mulVec, hB, hB'])
  have h3 : ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) * B = B * A0 Δ τ :=
    Matrix.toLin'.injective (LinearMap.ext fun v => by
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hB]
      simp only [hR, LinearEquiv.trans_apply]
      rw [N_act hd h, Am_crd])
  let u : (Matrix (Fin 3) (Fin 3) (Lsq K Δ))ˣ := ⟨B, B', h1, h2⟩
  have h4 : ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) = u.val * A0 Δ τ * u⁻¹.val := by
    change _ = B * A0 Δ τ * B'
    rw [← h3, mul_assoc, h1, mul_one]
  unfold HasTau
  rw [h4, Matrix.coe_units_inv, Matrix.charpoly_units_conj, companion_charpoly_factor]
end Alg
section Mid
variable {K : Type} [Field K] {Δ τ : K}
private theorem tor_of_fst (z : (Etau K τ)ˣ) (w : Sp Δ τ) (hw : w.1 = 0) :
    tor Δ z w = algebraMap K (Lsq K Δ) (quo z).re • w + algebraMap K (Lsq K Δ) (quo z).im • Am w := by
  obtain ⟨w₀, w₁⟩ := w
  obtain rfl : w₀ = 0 := hw
  ext <;> simp [tor, Am, ofE] <;> ring
private theorem tor_of_snd (z : (Etau K τ)ˣ) (w : Sp Δ τ) (hw : w.2 = 0) : tor Δ z w = w := by
  obtain ⟨w₀, w₁⟩ := w
  obtain rfl : w₁ = 0 := hw
  simp [tor]
variable {c : K} {d m : EL Δ τ} {δ : U3 Δ} {ι : (Etau K τ)ˣ →* U3 Δ} {Q : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)}
private theorem id1 (hd : IsDat c d m) (h : Models c d m δ ι Q) (t : (Etau K τ)ˣ) :
    (ι t : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) * (((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) - 1) =
      (algebraMap K (Lsq K Δ) (quo t).re • (1 : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) +
        algebraMap K (Lsq K Δ) (quo t).im • ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ))) *
      (((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) - 1) := by
  apply mat_ext Q
  intro y
  have e : (((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) - 1) *ᵥ Q y = Q (Am y - y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, N_act hd h, map_sub]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, ← h.tor, tor_of_fst t _ (by simp [Am]),
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, N_act hd h, map_add, map_smul, map_smul]
private theorem id2 (hd : IsDat c d m) (h : Models c d m δ ι Q) (t : (Etau K τ)ˣ) :
    (ι t : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) * (((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) * ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) -
        algebraMap K (Lsq K Δ) τ • ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) + 1) =
      ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) * ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) -
        algebraMap K (Lsq K Δ) τ • ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) + 1 := by
  apply mat_ext Q
  intro y
  have e : (((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) * ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) -
        algebraMap K (Lsq K Δ) τ • ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) + 1) *ᵥ Q y =
      Q (Am (Am y) - algebraMap K (Lsq K Δ) τ • Am y + y) := by
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      N_act hd h, N_act hd h, map_add, map_sub, map_smul]
  rw [← Matrix.mulVec_mulVec, e, ← h.tor, tor_of_snd]
  ext <;> simp [Am, ofE] <;> ring
end Mid
section Lin
variable {K : Type} [Field K]
private theorem col_of {T : Matrix (Fin 3) (Fin 3) K} {u v : Fin 3 → K}
    (h : T * diagonal u = diagonal v * diagonal u) (j : Fin 3) (hj : u j ≠ 0) (i : Fin 3) :
    T i j = diagonal v i j := by
  have := congrFun (congrFun h i) j
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal] at this
  exact mul_right_cancel₀ hj this
private theorem diag_of {T : Matrix (Fin 3) (Fin 3) K} {a b re im τ : K} (ha : a ≠ 1) (hb : b ≠ 1) (ht : 2 - τ ≠ 0)
    (hA : a * a - τ * a + 1 = 0) (hB : b * b - τ * b + 1 = 0)
    (h1 : T * (diagonal ![a, 1, b] - 1) = (re • (1 : Matrix (Fin 3) (Fin 3) K) + im • diagonal ![a, 1, b]) * (diagonal ![a, 1, b] - 1))
    (h2 : T * (diagonal ![a, 1, b] * diagonal ![a, 1, b] - τ • diagonal ![a, 1, b] + 1) =
      diagonal ![a, 1, b] * diagonal ![a, 1, b] - τ • diagonal ![a, 1, b] + 1) :
    T = diagonal ![re + im * a, 1, re + im * b] := by
  have e1 : (diagonal ![a, 1, b] - 1 : Matrix (Fin 3) (Fin 3) K) = diagonal ![a - 1, 0, b - 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  have e2 : (re • (1 : Matrix (Fin 3) (Fin 3) K) + im • diagonal ![a, 1, b]) = diagonal ![re + im * a, re + im, re + im * b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  have e3 : (diagonal ![a, 1, b] * diagonal ![a, 1, b] - τ • diagonal ![a, 1, b] + 1 : Matrix (Fin 3) (Fin 3) K) =
      diagonal ![0, 2 - τ, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hA, hB]
    ring
  rw [e1, e2] at h1
  rw [e3] at h2
  have h2' : T * diagonal ![0, 2 - τ, 0] = diagonal 1 * diagonal ![0, 2 - τ, 0] := by
    rw [h2, show (diagonal 1 : Matrix (Fin 3) (Fin 3) K) = 1 from Matrix.diagonal_one, one_mul]
  have c0 := col_of h1 0 (by simpa using sub_ne_zero.2 ha)
  have c2 := col_of h1 2 (by simpa using sub_ne_zero.2 hb)
  have c1 := col_of h2' 1 (by simpa using ht)
  ext i j
  fin_cases j
  · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl] ; rw [c0]; fin_cases i <;> simp
  · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl] ; rw [c1]; fin_cases i <;> simp
  · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl] ; rw [c2]; fin_cases i <;> simp
private theorem conj_ids {G Gi T D₀ Dm : Matrix (Fin 3) (Fin 3) K} {re im τ : K} (hG : Gi * G = 1) (hD : Dm * G = G * D₀)
    (h1 : T * (Dm - 1) = (re • (1 : Matrix (Fin 3) (Fin 3) K) + im • Dm) * (Dm - 1))
    (h2 : T * (Dm * Dm - τ • Dm + 1) = Dm * Dm - τ • Dm + 1) :
    (Gi * T * G) * (D₀ - 1) = (re • (1 : Matrix (Fin 3) (Fin 3) K) + im • D₀) * (D₀ - 1) ∧
    (Gi * T * G) * (D₀ * D₀ - τ • D₀ + 1) = D₀ * D₀ - τ • D₀ + 1 := by
  have hA : (Dm - 1) * G = G * (D₀ - 1) := by rw [sub_mul, mul_sub, one_mul, mul_one, hD]
  have hB : (re • (1 : Matrix (Fin 3) (Fin 3) K) + im • Dm) * G = G * (re • (1 : Matrix (Fin 3) (Fin 3) K) + im • D₀) := by
    rw [add_mul, mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hD, one_mul, mul_one]
  have hDD : Dm * Dm * G = G * (D₀ * D₀) := by rw [mul_assoc, hD, ← mul_assoc, hD, mul_assoc]
  have hC : (Dm * Dm - τ • Dm + 1) * G = G * (D₀ * D₀ - τ • D₀ + 1) := by
    rw [add_mul, sub_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hD, hDD, one_mul, mul_one]
  have cancel : ∀ X : Matrix (Fin 3) (Fin 3) K, Gi * (G * X) = X := fun X => by rw [← mul_assoc, hG, one_mul]
  constructor
  · calc Gi * T * G * (D₀ - 1) = Gi * (T * (Dm - 1)) * G := by
          simp only [mul_assoc]; rw [← hA]
      _ = Gi * (((re • (1 : Matrix (Fin 3) (Fin 3) K) + im • Dm) * G) * (D₀ - 1)) + 0 := by
          rw [h1, mul_assoc (re • (1 : Matrix (Fin 3) (Fin 3) K) + im • Dm), add_zero, mul_assoc Gi, mul_assoc _ (Dm - 1), hA]
      _ = _ := by rw [hB, add_zero, mul_assoc G, cancel]
  · calc Gi * T * G * (D₀ * D₀ - τ • D₀ + 1) = Gi * (T * (Dm * Dm - τ • Dm + 1)) * G := by
          simp only [mul_assoc]; rw [← hC]
      _ = _ := by rw [h2, mul_assoc Gi, hC, cancel]
end Lin
section Proj
variable {K : Type} [Field K] {Δ s τ : K}
private theorem pm_smul (hs : s * s = Δ) (x : K) (M : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) :
    (proj hs).mapMatrix (algebraMap K (Lsq K Δ) x • M) = x • (proj hs).mapMatrix M := by
  ext i j
  simp [proj]
  ring
private theorem pm_coe (hs : s * s = Δ) (g : U3 Δ) :
    (proj hs).mapMatrix (g : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) = (eU hs g : Matrix (Fin 3) (Fin 3) K) := rfl
variable {c : K} {d m : EL Δ τ} {δ : U3 Δ} {ι : (Etau K τ)ˣ →* U3 Δ} {Q : Sp Δ τ ≃ₗ[Lsq K Δ] (Fin 3 → Lsq K Δ)}
private theorem id1K (hs : s * s = Δ) (hd : IsDat c d m) (h : Models c d m δ ι Q) (t : (Etau K τ)ˣ) :
    (eU hs (ι t) : Matrix (Fin 3) (Fin 3) K) * ((eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K) - 1) =
      ((quo t).re • (1 : Matrix (Fin 3) (Fin 3) K) + (quo t).im • (eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K)) *
      ((eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K) - 1) := by
  have h1 := congrArg (proj hs).mapMatrix (id1 hd h t)
  rw [map_mul, map_mul, map_sub, map_add, pm_smul, pm_smul, map_one, pm_coe, pm_coe] at h1
  exact h1
private theorem id2K (hs : s * s = Δ) (hd : IsDat c d m) (h : Models c d m δ ι Q) (t : (Etau K τ)ˣ) :
    (eU hs (ι t) : Matrix (Fin 3) (Fin 3) K) * ((eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K) * (eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K) -
        τ • (eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K) + 1) =
      (eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K) * (eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K) -
        τ • (eU hs (δ * theta Δ δ) : Matrix (Fin 3) (Fin 3) K) + 1 := by
  have h1 := congrArg (proj hs).mapMatrix (id2 hd h t)
  rw [map_mul, map_add, map_sub, map_mul, pm_smul, map_one, pm_coe, pm_coe] at h1
  exact h1
end Proj
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem dg_val (x y z : kˣ) :
    ((dg ![x, y, z] : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) = diagonal ![(x : k), (y : k), (z : k)] := by
  rw [val_diagT]
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem conj_form {g₀ : GL (Fin 3) k} {T Dm : Matrix (Fin 3) (Fin 3) k} {a b r r' : kˣ} {re im τ : k}
    (hD : Dm * (g₀ : Matrix (Fin 3) (Fin 3) k) = (g₀ : Matrix (Fin 3) (Fin 3) k) * diagonal ![(a : k), 1, (b : k)])
    (ha : (a : k) ≠ 1) (hb : (b : k) ≠ 1) (ht : 2 - τ ≠ 0)
    (hA : (a : k) * a - τ * a + 1 = 0) (hB : (b : k) * b - τ * b + 1 = 0)
    (h1 : T * (Dm - 1) = (re • (1 : Matrix (Fin 3) (Fin 3) k) + im • Dm) * (Dm - 1))
    (h2 : T * (Dm * Dm - τ • Dm + 1) = Dm * Dm - τ • Dm + 1)
    (hr : re + im * a = r) (hr' : re + im * b = r') :
    T = ((g₀ * dg ![r, 1, r'] * g₀⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) := by
  have hGi : ((g₀⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) * (g₀ : Matrix (Fin 3) (Fin 3) k) = 1 := by
    rw [← Units.val_mul]; simp
  have hGG : (g₀ : Matrix (Fin 3) (Fin 3) k) * ((g₀⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) = 1 := by
    rw [← Units.val_mul]; simp
  obtain ⟨c1, c2⟩ := conj_ids hGi hD h1 h2
  have hT := diag_of ha hb ht hA hB c1 c2
  rw [hr, hr'] at hT
  rw [Units.val_mul, Units.val_mul, dg_val, Units.val_one, ← hT]
  simp only [mul_assoc]
  rw [hGG, mul_one, ← mul_assoc, hGG, one_mul]
end Loc
end UpperTheory.V.Z.Sym.Sig
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig
open Classical Loc Glob
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution : ModelG := by
  intro k _ _ _ _ O _ _ hO h2 Δ s hs hs0
  obtain ⟨-, hth, -, htau⟩ := eU_facts k O hO h2 Δ s hs hs0
  refine ⟨fun τ c d m δ ι Q hd hm => ⟨hasTau_of hd hm, fun t => ?_⟩, ?_⟩
  · rw [mul_assoc, comm_U hm t, ← mul_assoc, inv_mul_cancel, one_mul]
  intro a ha c d m δ ι Q hd hm
  have hab : (a : k) * ((a⁻¹ : kˣ) : k) = 1 := by simp
  have hcp := (htau δ _).1 (hasTau_of hd hm)
  have hcp' : ((eU hs δ * th k 3 (eU hs δ) : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k).charpoly =
      (X - C 1) * (X - C (a : k)) * (X - C ((a⁻¹ : kˣ) : k)) := by
    have e : (C (a : k) : k[X]) * C ((a⁻¹ : kˣ) : k) = 1 := by rw [← C_mul, hab, C_1]
    rw [hcp]
    simp only [C_add, C_1]
    linear_combination (-(X - 1 : k[X])) * e
  obtain ⟨g₀, x, y, z, hδ, hxz⟩ := (normalG k).2 _ a ha hcp'
  have hN := (normalG k).1 g₀ x y z
  rw [← hδ, hxz, show z / x = a⁻¹ by rw [← hxz, inv_div]] at hN
  refine ⟨g₀, x, y, z, hδ, hxz, fun t => ?_⟩
  have hDm : eU hs (δ * theta Δ δ) = g₀ * dg ![a, 1, a⁻¹] * g₀⁻¹ := by rw [map_mul, hth, hN]
  have hDG : ((eU hs (δ * theta Δ δ) : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) * (g₀ : Matrix (Fin 3) (Fin 3) k) =
      (g₀ : Matrix (Fin 3) (Fin 3) k) * diagonal ![(a : k), 1, ((a⁻¹ : kˣ) : k)] := by
    have e : eU hs (δ * theta Δ δ) * g₀ = g₀ * dg ![a, 1, a⁻¹] := by rw [hDm, inv_mul_cancel_right]
    have e' := congrArg (fun g : GL (Fin 3) k => (g : Matrix (Fin 3) (Fin 3) k)) e
    simp only [Units.val_mul] at e'
    rw [e', dg_val, Units.val_one]
  have ha1 : (a : k) ≠ 1 := fun e => by simp [e] at ha
  have hb1 : ((a⁻¹ : kˣ) : k) ≠ 1 := fun e => ha1 (by rw [e, mul_one] at hab; exact hab)
  have ht : 2 - ((a : k) + (a⁻¹ : kˣ)) ≠ 0 := fun e => hd.reg (by
    have e' : (a : k) + (a⁻¹ : kˣ) = 2 := by linear_combination -e
    rw [e']; norm_num)
  obtain ⟨-, -, hr⟩ := roots k O hO a ha
  obtain ⟨r1, r2⟩ := hr t
  have r1' : (quo t).re + (quo t).im * (a : k) = (((evU (root_left a) / evU (root_right a)) t : kˣ) : k) := by
    rw [MonoidHom.div_apply, ← r1, mul_comm (quo t).im]; rfl
  have r2' : (quo t).re + (quo t).im * ((a⁻¹ : kˣ) : k) = ((((evU (root_left a) / evU (root_right a)) t)⁻¹ : kˣ) : k) := by
    rw [MonoidHom.div_apply, inv_div, ← r2, mul_comm (quo t).im]; rfl
  apply Units.ext
  exact conj_form hDG ha1 hb1 ht (by linear_combination -hab) (by linear_combination -hab)
    (id1K hs hd hm t) (id2K hs hd hm t) r1' r2'
end UpperTheory.V.Z.Sym.Sig
