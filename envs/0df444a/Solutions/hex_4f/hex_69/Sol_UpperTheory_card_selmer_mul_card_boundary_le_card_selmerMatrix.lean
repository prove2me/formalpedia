-- Prove2me | solution 1 for UpperTheory.card_selmer_mul_card_boundary_le_card_selmerMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:01:53.273504+00:00
-- url     : https://prove2.me/submissions/658cc420-a37f-4a99-b436-736aa0c86c81

import Definitions.hex_8f.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_OdKill
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_FinAm
import Definitions.hex_63.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SelmerModuleFiniteness_CardSelmerMulCardBoundaryLeCardSelmerMatrix
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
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
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_b4.hex_78.Thm_UpperTheory_V_Pa_B2_odKill
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_11.hex_e3.Thm_UpperTheory_V_Pa_adicLC
import Theorems.hex_d1.hex_65.Thm_UpperTheory_V_Pa_finAm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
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
attribute [local simp] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] UpperTheory.V.Pa.DD.map_a
attribute [local simp] UpperTheory.V.Pa.DD.map_ep
attribute [local simp] UpperTheory.V.Pa.DD.map_eta
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
private theorem selCard_diag {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n) (X : Type) [CommRing X]
    [Algebra x.A X] (v : F.Vl) (Z : Matrix (Fin n) (Fin n) X) (hZ : Z ∈ Od x.A X n x.a) (i : Fin n) :
    (x.wiX X v * Z * x.wX X v) i i = 0 := by
  let E : Matrix (Fin n) (Fin n) X := Matrix.diagonal fun k => if (k : ℕ) < x.a then 1 else 0
  let E' : Matrix (Fin n) (Fin n) X := Matrix.diagonal fun k => if x.ty v k then 1 else 0
  have hwi : x.wiX X v * x.wX X v = 1 := by
    simp only [NP.wiX, NP.wX]
    rw [← Matrix.map_mul, (x.w v).inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hw' : x.wX X v * x.wiX X v = 1 := by
    simp only [NP.wiX, NP.wX]
    rw [← Matrix.map_mul, (x.w v).mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hEw : E * x.wX X v = x.wX X v * E' := by
    ext i j
    simp only [E, E', Matrix.diagonal_mul, Matrix.mul_diagonal, NP.wX, Matrix.map_apply]
    by_cases h : decide ((i : ℕ) < x.a) = x.ty v j
    · by_cases hi : (i : ℕ) < x.a
      · have ht : x.ty v j = true := by rw [← h]; simp [hi]
        simp [hi, ht]
      · have ht : x.ty v j = false := by rw [← h]; simp [hi]
        simp [hi, ht]
    · rw [x.w_blk v i j h]
      simp
  have hEwi : x.wiX X v * E = E' * x.wiX X v := by
    calc x.wiX X v * E = x.wiX X v * E * (x.wX X v * x.wiX X v) := by rw [hw', Matrix.mul_one]
    _ = x.wiX X v * (E * x.wX X v) * x.wiX X v := by simp only [Matrix.mul_assoc]
    _ = x.wiX X v * (x.wX X v * E') * x.wiX X v := by rw [hEw]
    _ = E' * x.wiX X v := by rw [← Matrix.mul_assoc (x.wiX X v), hwi, Matrix.one_mul]
  have hEZ : E * Z = Z - Z * E := by
    ext k l
    simp only [E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply]
    have hk := hZ k l
    by_cases hkl : ((k : ℕ) < x.a ↔ (l : ℕ) < x.a)
    · have h0 : Z k l = 0 := by simpa using hk.1 hkl
      simp [h0]
    · by_cases hka : (k : ℕ) < x.a
      · have hla : ¬ (l : ℕ) < x.a := fun h => hkl ⟨fun _ => h, fun _ => hka⟩
        simp [hka, hla]
      · have hla : (l : ℕ) < x.a := by
          by_contra h
          exact hkl ⟨fun h' => absurd h' hka, fun h' => absurd h' h⟩
        simp [hka, hla]
  have hM : E' * (x.wiX X v * Z * x.wX X v) =
      x.wiX X v * Z * x.wX X v - x.wiX X v * Z * x.wX X v * E' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hEwi, Matrix.mul_assoc (x.wiX X v) E Z, hEZ,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [hEw]
  have hii := congrFun (congrFun hM i) i
  simp only [E', Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply] at hii
  by_cases ht : x.ty v i
  · simpa [ht] using hii
  · simpa [ht] using hii.symm
private theorem selCard_one {A Γ : Type} [CommRing A] [Group Γ] [TopologicalSpace Γ] (M : FRep A Γ) (y : Z1 M.ρ) :
    y.1 1 = 0 := by
  have := y.2.2 1 1
  simpa using this
private theorem selCard_mk {A Γ : Type} [CommRing A] [Group Γ] [TopologicalSpace Γ] (M : FRep A Γ) (y : Z1 M.ρ)
    (m : M.X) : (Submodule.Quotient.mk (y + selCard_d M m) : H1 M.ρ) = Submodule.Quotient.mk y := by
  apply (Submodule.Quotient.eq _).2
  show ((y + selCard_d M m - y : Z1 M.ρ) : _ → M.X) ∈ B1 M.ρ
  rw [add_sub_cancel_left, mem_coboundaries1]
  exact ⟨m, fun g => rfl⟩
private theorem selCard_norm {A Γ : Type} [CommRing A] [Group Γ] [TopologicalSpace Γ] (M : FRep A Γ)
    (h2 : IsUnit (2 : A)) (c : Γ) (hc : c * c = 1) (s : H1 M.ρ) :
    ∃ y : Z1 M.ρ, y.1 c = 0 ∧ Submodule.Quotient.mk y = s := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ s
  have hcc : M.ρ c (y.1 c) = -y.1 c := by
    have h := y.2.2 c c
    rw [hc, selCard_one M y] at h
    exact (eq_neg_of_add_eq_zero_right h.symm)
  refine ⟨y + selCard_d M (((h2.unit⁻¹ : Aˣ) : A) • y.1 c), ?_, selCard_mk M y _⟩
  show y.1 c + (M.ρ c (((h2.unit⁻¹ : Aˣ) : A) • y.1 c) - ((h2.unit⁻¹ : Aˣ) : A) • y.1 c) = 0
  rw [map_smul, hcc]
  have h2u : ((h2.unit⁻¹ : Aˣ) : A) * 2 = 1 := by simp
  have hsplit : (((h2.unit⁻¹ : Aˣ) : A) * 2) • y.1 c =
      ((h2.unit⁻¹ : Aˣ) : A) • y.1 c + ((h2.unit⁻¹ : Aˣ) : A) • y.1 c := by
    rw [mul_two, add_smul]
  rw [h2u, one_smul] at hsplit
  rw [smul_neg]
  calc y.1 c + (-(((h2.unit⁻¹ : Aˣ) : A) • y.1 c) - ((h2.unit⁻¹ : Aˣ) : A) • y.1 c)
      = y.1 c - (((h2.unit⁻¹ : Aˣ) : A) • y.1 c + ((h2.unit⁻¹ : Aˣ) : A) • y.1 c) := by abel
    _ = 0 := by rw [← hsplit, sub_self]
private theorem selCard_inj {l : ℕ} [Fact l.Prime] {L : Loc} (G : Glob l L) {A : Type} [CommRing A] (M : FRep A G.Γ)
    (y y' : Z1 M.ρ) (h : y.1 G.c = 0) (h' : y'.1 G.c = 0) (H : ∀ g : G.G₀, y.1 g = y'.1 g) : y = y' := by
  have hc2 : ∀ z : Z1 M.ρ, z.1 G.c = 0 → ∀ g, z.1 (g * G.c) = z.1 g := by
    intro z hz g
    rw [z.2.2, hz, map_zero, add_zero]
  apply Subtype.ext
  funext g
  rcases Int.units_eq_one_or (G.η g) with hg | hg
  · exact H ⟨g, hg⟩
  · have hk : G.η (g * G.c) = 1 := by rw [map_mul, hg, G.η_c]; rfl
    rw [← hc2 y h g, ← hc2 y' h' g]
    exact H ⟨g * G.c, hk⟩
private theorem selCard_loc {A Γ : Type} [CommRing A] [Group Γ] [TopologicalSpace Γ] {P : Pl Γ} (D : Dat A P)
    (y : Z1 D.M.ρ) (hy : (Submodule.Quotient.mk y : H1 D.M.ρ) ∈ D.Sel) (w : P.ι) :
    ∃ m : D.M.X, ∀ g ∈ P.J w, D.π w (y.1 (P.φ w g)) = (D.Q w).ρ g (D.π w m) - D.π w m ∧
      D.π w (y.1 (P.φ w g) - (D.M.ρ (P.φ w g) m - m)) = 0 := by
  have h1 := (Submodule.mem_iInf _).1 hy w
  simp only [Submodule.mem_comap, H1ur, LinearMap.mem_ker, Dat.loc1, pairH1DecompositionMap, resH1, Submodule.mapQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype, mem_coboundaries1] at h1
  obtain ⟨q, hq⟩ := h1
  obtain ⟨m, rfl⟩ := D.surj w q
  refine ⟨m, fun g hg => ?_⟩
  have e2 : D.π w (y.1 (P.φ w g)) = (D.Q w).ρ g (D.π w m) - D.π w m := hq ⟨g, hg⟩
  refine ⟨e2, ?_⟩
  rw [map_sub, map_sub, D.equiv, e2, sub_self]
private theorem selCard_mem {l : ℕ} [Fact l.Prime] {L : Loc} {G G0 : Glob l L} {h : G.Hom G0} {n : ℕ}
    {x : NP G0.frame n} {e : ℕ} {D : Dat x.A (plOf G)} (o : IsOd h x (x.Am e) D) (y : Z1 D.M.ρ) (hc : y.1 G.c = 0)
    (hy : (Submodule.Quotient.mk y : H1 D.M.ρ) ∈ D.Sel) :
    (fun g : G.G₀ => (o.e (y.1 g) : Matrix (Fin n) (Fin n) (x.Am e))) ∈ SelM h x (x.Am e) := by
  have hl : ∀ m1 m2 : D.M.X, ((o.e (m1 - m2) : Matrix (Fin n) (Fin n) (x.Am e))) =
      (o.e m1 : Matrix (Fin n) (Fin n) (x.Am e)) - o.e m2 := fun m1 m2 => by
    rw [map_sub, Submodule.coe_sub]
  have ha : ∀ m1 m2 : D.M.X, ((o.e (m1 + m2) : Matrix (Fin n) (Fin n) (x.Am e))) =
      (o.e m1 : Matrix (Fin n) (Fin n) (x.Am e)) + o.e m2 := fun m1 m2 => by
    rw [map_add, Submodule.coe_add]
  have hcoc : ∀ a b : G.Γ, y.1 (a * b) = y.1 a + D.M.ρ a (y.1 b) := y.2.2
  have hcinv : G.c⁻¹ = G.c := inv_eq_of_mul_eq_one_right G.c_sq
  refine ⟨fun g => (o.e _).2, fun i j => ?_, fun g g' => ?_, fun g => ?_, fun u g hg => ?_, fun v => ?_⟩
  · obtain ⟨-, -, -, -, -, ht, -⟩ := finAm l G0.frame n x e 0
    rw [adicLC _ _ _ e _ ht]
    have hyc : IsLocallyConstant y.1 := (IsLocallyConstant.iff_continuous _).2 y.2.1
    exact (hyc.comp_continuous continuous_subtype_val).comp
      fun m => (o.e m : Matrix (Fin n) (Fin n) (x.Am e)) i j
  · show (o.e (y.1 ((g * g' : G.frame.G₀) : G.Γ)) : Matrix (Fin n) (Fin n) (x.Am e)) =
      o.e (y.1 g) + x.ρX (x.Am e) (h.p₀ g) * o.e (y.1 g') * x.ρX (x.Am e) (h.p₀ g⁻¹)
    rw [Subgroup.coe_mul, hcoc, ha, o.act]
  · show (o.e (y.1 ((G.frame.conj g : G.frame.G₀) : G.Γ)) : Matrix (Fin n) (Fin n) (x.Am e)) =
      -(o.e (y.1 g) : Matrix (Fin n) (Fin n) (x.Am e))ᵀ
    have hcj : ((G.frame.conj g : G.frame.G₀) : G.Γ) = G.c * (g : G.Γ) * G.c⁻¹ := rfl
    rw [hcj, hcoc, hcoc, hcinv, hc, map_zero, add_zero, zero_add, o.actc]
  · obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.1 hg
    obtain ⟨m, hm⟩ := selCard_loc D y hy (Sum.inr u)
    have h0 := (hm g' hg').1
    have hk := (odKill l L G G0 h n x (x.Am e) D o).2.2 u g' hg' (D.π (Sum.inr u) m)
    have hz : y.1 ((plOf G).φ (Sum.inr u) g') = 0 := by
      apply o.kerU u
      rw [map_zero, h0]
      exact sub_eq_zero.2 hk
    show (o.e (y.1 ((plOf G).φ (Sum.inr u) g')) : Matrix (Fin n) (Fin n) (x.Am e)) = 0
    rw [hz, map_zero, Submodule.coe_zero]
  · obtain ⟨m, hm⟩ := selCard_loc D y hy (Sum.inl v)
    refine ⟨o.e m, (o.e m).2, fun g => ⟨fun i j hij => ?_, fun _ i => ?_⟩⟩
    · have hE : ((o.e (y.1 ((G.φ v g : G.frame.G₀) : G.Γ) - (D.M.ρ ((G.φ v g : G.frame.G₀) : G.Γ) m - m)) :
            Matrix (Fin n) (Fin n) (x.Am e))) =
          (o.e (y.1 ((G.φ v g : G.frame.G₀) : G.Γ)) : Matrix (Fin n) (Fin n) (x.Am e)) -
            dY G.frame (fun g => x.ρX (x.Am e) (h.p₀ g)) (o.e m) (G.φ v g) := by
        rw [hl, hl, o.act]
        rfl
      have hk : (x.wiX (x.Am e) v * (o.e (y.1 ((G.φ v g : G.frame.G₀) : G.Γ) -
          (D.M.ρ ((G.φ v g : G.frame.G₀) : G.Γ) m - m)) : Matrix (Fin n) (Fin n) (x.Am e)) *
            x.wX (x.Am e) v) i j = 0 :=
        (o.kerV v _).1 (hm g (Subgroup.mem_top g)).2 i j hij
      rw [hE] at hk
      exact hk
    · have hE : ((o.e (y.1 ((G.φ v g : G.frame.G₀) : G.Γ) - (D.M.ρ ((G.φ v g : G.frame.G₀) : G.Γ) m - m)) :
            Matrix (Fin n) (Fin n) (x.Am e))) =
          (o.e (y.1 ((G.φ v g : G.frame.G₀) : G.Γ)) : Matrix (Fin n) (Fin n) (x.Am e)) -
            dY G.frame (fun g => x.ρX (x.Am e) (h.p₀ g)) (o.e m) (G.φ v g) := by
        rw [hl, hl, o.act]
        rfl
      have hk := selCard_diag x (x.Am e) v _
        (o.e (y.1 ((G.φ v g : G.frame.G₀) : G.Γ) - (D.M.ρ ((G.φ v g : G.frame.G₀) : G.Γ) m - m))).2 i
      rw [hE] at hk
      exact hk
end

set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
namespace UpperTheory
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (e : ℕ) (D : Dat x.A (plOf G)), l ≠ 2 → IsOd h x (x.Am e) D → (SelM h x (x.Am e)).Finite → Nat.card D.Sel * (BdM h x (x.Am e)).ncard ≤ (SelM h x (x.Am e)).ncard := by
  intro l _ L G G0 h n x e D hl o hfin
  classical
  have h2 : IsUnit (2 : x.A) := (finAm l G0.frame n x e 0).2.2.2.2.2.2.2.1 hl
  have ys : ∀ s : D.Sel, ∃ y : Z1 D.M.ρ, y.1 G.c = 0 ∧ Submodule.Quotient.mk y = (s : H1 D.M.ρ) :=
    fun s => selCard_norm D.M h2 G.c G.c_sq s
  choose Ys hYc hYs using ys
  have bd : ∀ b : BdM h x (x.Am e), ∃ m : D.M.X, D.M.ρ G.c m = m ∧
      b.1 = fun g : G.frame.G₀ => (o.e ((selCard_d D.M m).1 (g : G.Γ)) : Matrix (Fin n) (Fin n) (x.Am e)) := by
    rintro ⟨b, Y, hY, hYt, rfl⟩
    refine ⟨o.e.symm ⟨Y, hY⟩, ?_, ?_⟩
    · apply o.e.injective
      apply Subtype.ext
      rw [o.actc, LinearEquiv.apply_symm_apply]
      show -Yᵀ = Y
      rw [hYt, neg_neg]
    · funext g
      have hd : (selCard_d D.M (o.e.symm ⟨Y, hY⟩)).1 (g : G.Γ) =
          D.M.ρ (g : G.Γ) (o.e.symm ⟨Y, hY⟩) - o.e.symm ⟨Y, hY⟩ := rfl
      rw [hd, map_sub, Submodule.coe_sub, o.act, LinearEquiv.apply_symm_apply]
      rfl
  choose mb hmbc hmb using bd
  have hz : ∀ (s : D.Sel) (b : BdM h x (x.Am e)), (Ys s + selCard_d D.M (mb b)).1 G.c = 0 := by
    intro s b
    show (Ys s).1 G.c + (D.M.ρ G.c (mb b) - mb b) = 0
    rw [hmbc, sub_self, add_zero, hYc]
  have hS : ∀ s b, (Submodule.Quotient.mk (Ys s + selCard_d D.M (mb b)) : H1 D.M.ρ) ∈ D.Sel := by
    intro s b
    rw [selCard_mk, hYs]
    exact s.2
  let Φ : D.Sel × BdM h x (x.Am e) → SelM h x (x.Am e) := fun p =>
    ⟨_, selCard_mem o _ (hz p.1 p.2) (hS p.1 p.2)⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨s, b⟩ ⟨s', b'⟩ hp
    have hv := congrArg Subtype.val hp
    have heq : Ys s + selCard_d D.M (mb b) = Ys s' + selCard_d D.M (mb b') := by
      apply selCard_inj G D.M _ _ (hz s b) (hz s' b')
      intro g
      have hg := congrFun hv g
      exact o.e.injective (Subtype.ext hg)
    have hss : s = s' := by
      apply Subtype.ext
      rw [← hYs s, ← hYs s', ← selCard_mk D.M (Ys s) (mb b), ← selCard_mk D.M (Ys s') (mb b'), heq]
    subst hss
    have hdd : selCard_d D.M (mb b) = selCard_d D.M (mb b') := add_left_cancel heq
    have hbb : b = b' := by
      apply Subtype.ext
      rw [hmb b, hmb b', hdd]
    rw [hbb]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  haveI := hfin.to_subtype
  exact Nat.card_le_card_of_injective Φ hinj
end UpperTheory
