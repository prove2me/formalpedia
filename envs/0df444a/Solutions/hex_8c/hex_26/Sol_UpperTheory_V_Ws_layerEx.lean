-- Prove2me | solution 1 for UpperTheory.V.Ws.layerEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:07:02.793289+00:00
-- url     : https://prove2.me/submissions/ba80f57e-6b53-4969-be71-16a581571e33

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_71.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_MkTower
import Definitions.hex_41.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContTw
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
import Definitions.hex_84.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_LayerEx
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_CNorm_IsKum_pow_apply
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
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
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
import Theorems.hex_b8.hex_4b.Thm_KStar_TotallyRealRoots_isOpen_princ
import Theorems.hex_1f.hex_67.Thm_KStar_TotallyRealRoots_mem_of_isClosed
import Theorems.hex_8c.hex_cc.Thm_KStar_TotallyRealRoots_princ_anti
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
import Theorems.hex_29.hex_ed.Thm_UpperTheory_V_Base_contTw
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_44.hex_1c.Thm_UpperTheory_V_Ws_mkTower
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
private theorem le_iff {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [Normal k Ω] (F : IntermediateField k Ω)
    (hF : Normal k F) : (∀ a b : F ≃ₐ[k] F, a * b = b * a) ↔ ∀ a b : Ω ≃ₐ[k] Ω, a * b * a⁻¹ * b⁻¹ ∈ F.fixingSubgroup := by
  haveI := hF
  constructor
  · intro hcomm a b
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have key : AlgEquiv.restrictNormalHom F (a * b * a⁻¹ * b⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      rw [hcomm (AlgEquiv.restrictNormalHom F a)]
      group
    have := AlgEquiv.restrictNormalHom_apply F (a * b * a⁻¹ * b⁻¹) ⟨x, hx⟩
    rw [key] at this
    simpa using this.symm
  · intro h a b
    obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := F) Ω a
    obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := F) Ω b
    have key : AlgEquiv.restrictNormalHom F (a' * b' * a'⁻¹ * b'⁻¹) = 1 := by
      refine AlgEquiv.ext fun x => Subtype.ext ?_
      rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply]
      exact (IntermediateField.mem_fixingSubgroup_iff F _).1 (h a' b') x x.2
    simp only [map_mul, map_inv] at key
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at key
    exact key
private theorem le_field {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (H : Subgroup (G ℚ Ω))
    (ho : IsOpen (H : Set (G ℚ Ω))) (hc : ∀ a b : G ℚ Ω, a * b * a⁻¹ * b⁻¹ ∈ H)
    (hr : ∀ (φ : Ω →+* ℂ) (σ : G ℚ Ω), ComplexEmbedding.IsConj φ σ → σ ∈ H) :
    ∃ F : IntermediateField ℚ Ω, F.fixingSubgroup = H ∧ NumberField F ∧ IsTotallyReal F ∧ IsAbelianGalois ℚ F := by
  let Hc : ClosedSubgroup (G ℚ Ω) := ⟨H, Subgroup.isClosed_of_isOpen H ho⟩
  let F := IntermediateField.fixedField H
  have hfix : F.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  have hfd : FiniteDimensional ℚ F :=
    (InfiniteGalois.isOpen_iff_finite F).1 (by rw [hfix]; exact ho)
  have hnorm : H.Normal := ⟨fun n hn g => by
    have := H.mul_mem (hc g n) hn
    simpa using this⟩
  have hgal : IsGalois ℚ F := (InfiniteGalois.normal_iff_isGalois F).1 (by rw [hfix]; exact hnorm)
  have hcomm := (le_iff F hgal.to_normal).2 (by rw [hfix]; exact hc)
  refine ⟨F, hfix, @NumberField.mk _ _ inferInstance hfd, ⟨fun v => ?_⟩, ?_⟩
  · rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    set ψ := v.embedding
    letI : Algebra F ℂ := ψ.toAlgebra
    haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
    haveI : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let φ₀ : Ω →ₐ[F] ℂ := IsAlgClosed.lift (M := ℂ) (R := F) (S := Ω)
    let φ : Ω →+* ℂ := φ₀.toRingHom
    letI : Algebra Ω ℂ := φ.toAlgebra
    haveI : IsScalarTower ℚ Ω ℂ := IsScalarTower.of_algebraMap_eq fun x => by
      rw [RingHom.algebraMap_toAlgebra, eq_ratCast (algebraMap ℚ Ω), eq_ratCast (algebraMap ℚ ℂ), map_ratCast]
    let σ : G ℚ Ω := (Complex.conjAe.restrictScalars ℚ).restrictNormal Ω
    have hσ : ∀ x, φ (σ x) = starRingEnd ℂ (φ x) := fun x =>
      AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Ω x
    have hconj : NumberField.ComplexEmbedding.IsConj φ σ := RingHom.ext fun x => by
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
      exact (hσ x).symm
    have hmem : σ ∈ F.fixingSubgroup := by
      rw [hfix]
      exact hr φ σ hconj
    refine RingHom.ext fun y => ?_
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
    have h1 : ψ y = φ (y : Ω) := (φ₀.commutes y).symm
    rw [h1, ← hσ, (IntermediateField.mem_fixingSubgroup_iff F σ).1 hmem y y.2]
  · exact @IsAbelianGalois.mk _ _ _ _ _ hgal ⟨⟨fun a b => hcomm a b⟩⟩
private theorem le_pow {l : ℕ} [hl : Fact l.Prime] (u : ℤ_[l]ˣ) (m : ℕ) :
    (u ^ (l - 1)) ^ l ^ m ∈ KStar.TotallyRealRoots.princ l (m + 1) := by
  haveI : NeZero (l ^ (m + 1)) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  show KStar.TotallyRealRoots.redPow l (m + 1) ((u ^ (l - 1)) ^ l ^ m) = 1
  rw [map_pow, map_pow, ← pow_mul, mul_comm]
  have ht : (l ^ (m + 1)).totient = l ^ m * (l - 1) := by
    rw [Nat.totient_prime_pow hl.out (by omega), Nat.add_sub_cancel]
  rw [← ht]
  exact ZMod.pow_totient _
private theorem le_one {l : ℕ} [hl : Fact l.Prime] (u : ℤ_[l]ˣ) (h : ∀ m, u ∈ KStar.TotallyRealRoots.princ l m) : u = 1 := by
  refine KStar.TotallyRealRoots.mem_of_isClosed (U := ⊥) isClosed_singleton fun b => ⟨1, one_mem _, ?_⟩
  rw [map_one]
  exact (h b).symm
private theorem le_compact {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    {l : ℕ} [Fact l.Prime] (χ : Γ →* ℤ_[l]ˣ) (hχ : Continuous χ) (H U : Subgroup Γ) (hH : IsClosed (H : Set Γ))
    (hU : IsOpen (U : Set Γ)) (h : ∀ g ∈ H, χ g = 1 → g ∈ U) :
    ∃ m, ∀ g ∈ H, χ g ∈ KStar.TotallyRealRoots.princ l m → g ∈ U := by
  by_contra hne
  push_neg at hne
  let t : ℕ → Set Γ := fun m =>
    ((H : Set Γ) ∩ (U : Set Γ)ᶜ) ∩ χ ⁻¹' (KStar.TotallyRealRoots.princ l m : Set ℤ_[l]ˣ)
  have hcl : ∀ m, IsClosed (t m) := fun m =>
    (hH.inter hU.isClosed_compl).inter
      ((Subgroup.isClosed_of_isOpen _ (KStar.TotallyRealRoots.isOpen_princ m)).preimage hχ)
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun m => Set.inter_subset_inter_right _
      (Set.preimage_mono fun x hx => KStar.TotallyRealRoots.princ_anti (Nat.le_succ m) hx))
    (fun m => by
      obtain ⟨g, hgH, hgm, hgU⟩ := hne m
      exact ⟨g, ⟨hgH, hgU⟩, hgm⟩)
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hg
  have h1 : χ g = 1 := le_one _ (fun m => (hg m).2)
  exact (hg 0).1.2 (h g (hg 0).1.1 h1)
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ T : Tower D, T.Fit → TameL l T.F → ∀ n : ℕ, ∃ (T' : Tower D) (m : ℕ), T.Le T' ∧ IsLayer l m T.F T'.F ∧ T'.Deep ∧ n ≤ T'.d := by
  intro Ω _ _ _ l _ c D hD T hfit htame n
  obtain ⟨ho, -⟩ := hfit
  haveI := T.abF
  haveI := T.nF
  haveI := T.nK
  haveI := T.cmK
  haveI := T.realF
  have hl2 : l ≠ 2 := hD.l_odd
  have hlp : l.Prime := Fact.out
  have hl2le := hlp.two_le
  have hχc : Continuous (cycZ ℚ Ω l) := (contTw ℚ Ω l).1
  let χ' : G ℚ Ω →* ℤ_[l]ˣ := (cycZ ℚ Ω l) ^ (l - 1)
  have hχ' : ∀ g, χ' g = cycZ ℚ Ω l g ^ (l - 1) := fun g => MonoidHom.pow_apply _ _ _
  have hχ'c : Continuous χ' := by
    have : (χ' : G ℚ Ω → ℤ_[l]ˣ) = fun g => cycZ ℚ Ω l g ^ (l - 1) := funext hχ'
    rw [this]
    exact hχc.pow _
  obtain ⟨mk, hmk, hkc⟩ := ho.kc
  have hcop : l.Coprime (l - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hlp).2 fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega
  have he : l.Coprime ((l - 1) * mk) := Nat.Coprime.mul_right hcop hmk
  let U : Subgroup (G ℚ Ω) := (D.ψ ^ ((l - 1) * mk)).ker
  have hU : IsOpen (U : Set (G ℚ Ω)) := Subgroup.isOpen_mono (fun g hg => by
      rw [MonoidHom.mem_ker] at hg ⊢
      rw [MonoidHom.pow_apply, hg, one_pow]) hD.psi_open
  have hHc : IsClosed (T.F.fixingSubgroup : Set (G ℚ Ω)) := IntermediateField.fixingSubgroup_isClosed T.F
  obtain ⟨m0, hm0⟩ := le_compact χ' hχ'c T.F.fixingSubgroup U hHc hU (fun g hg h1 => by
    let g1 : G T.F Ω := IntermediateField.fixingSubgroupEquiv T.F ⟨g ^ (l - 1), pow_mem hg _⟩
    have hres : resQ T.F g1 = g ^ (l - 1) := by
      ext x
      simp [g1, IntermediateField.fixingSubgroupEquiv]
    have hcyc : cycZ T.F Ω l g1 = 1 := by
      show cyclotomicCharacter Ω l (MulSemiringAction.toRingAut (G T.F Ω) Ω g1) = 1
      have : MulSemiringAction.toRingAut (G T.F Ω) Ω g1 =
          MulSemiringAction.toRingAut (G ℚ Ω) Ω (g ^ (l - 1)) := RingEquiv.ext fun x => by
        show g1 x = (g ^ (l - 1)) x
        rw [← hres]
        rfl
      rw [this]
      show cycZ ℚ Ω l (g ^ (l - 1)) = 1
      rw [map_pow, ← hχ']
      exact h1
    show (D.ψ ^ ((l - 1) * mk)) g = 1
    rw [MonoidHom.pow_apply, pow_mul, ← map_pow, ← hres]
    exact hkc g1 hcyc)
  have hs0 : (D.s0 : G ℚ Ω) ∈ Ine (D.pl l) := hD.decompSigma_mem.1.1
  obtain ⟨k, hk, hsk⟩ := htame (D.pl l) (hD.pl_over l hlp) _ hs0
  obtain ⟨s, hs⟩ : ∃ s : G ℚ Ω, s = (D.s0 : G ℚ Ω) ^ k := ⟨_, rfl⟩
  rw [← hs] at hsk
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hk
    omega
  have hsinf : ¬ IsOfFinOrder (cycZ ℚ Ω l s) := by
    intro hfin
    apply hD.decompSigma_ord
    rw [hs, map_pow] at hfin
    exact hfin.of_pow hk0
  have hnt : ∀ t, 0 < t → χ' (s ^ t) ≠ 1 := by
    intro t ht h1
    apply hsinf
    rw [hχ', map_pow, ← pow_mul] at h1
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨t * (l - 1), Nat.mul_pos ht (by omega), h1⟩
  have hfar : ∀ t, ∃ M, 0 < t → χ' (s ^ t) ∉ KStar.TotallyRealRoots.princ l M := by
    intro t
    by_cases ht : 0 < t
    · by_contra hall
      push_neg at hall
      exact hnt t ht (le_one _ fun M => (hall M).2)
    · exact ⟨0, fun h => absurd h ht⟩
  choose f hf using hfar
  obtain ⟨m, hm⟩ : ∃ m, m = m0 + ∑ t ∈ Finset.range n, f t := ⟨_, rfl⟩
  have hm0' : m0 ≤ m + 1 := by omega
  have hmt : ∀ t, 0 < t → t < n → χ' (s ^ t) ∉ KStar.TotallyRealRoots.princ l (m + 1) := by
    intro t ht htn hmem
    apply hf t ht
    refine KStar.TotallyRealRoots.princ_anti ?_ hmem
    have := Finset.single_le_sum (f := f) (fun i _ => Nat.zero_le _) (Finset.mem_range.2 htn)
    omega
  let Hm : Subgroup (G ℚ Ω) := T.F.fixingSubgroup ⊓ (KStar.TotallyRealRoots.princ l (m + 1)).comap χ'
  have hHm : ∀ g, g ∈ Hm ↔ g ∈ T.F.fixingSubgroup ∧ cycZ ℚ Ω l g ^ (l - 1) ∈ KStar.TotallyRealRoots.princ l (m + 1) := by
    intro g
    rw [← hχ']
    rfl
  have hopen : IsOpen (Hm : Set (G ℚ Ω)) :=
    (IntermediateField.fixingSubgroup_isOpen T.F).inter ((KStar.TotallyRealRoots.isOpen_princ (m + 1)).preimage hχ'c)
  have hcomm : ∀ a b : G ℚ Ω, a * b * a⁻¹ * b⁻¹ ∈ Hm := by
    intro a b
    rw [hHm]
    have hN : Normal ℚ T.F := T.abF.toIsGalois.to_normal
    have hcT : ∀ x y : T.F ≃ₐ[ℚ] T.F, x * y = y * x := fun x y => T.abF.toIsMulCommutative.is_comm.comm x y
    refine ⟨(le_iff T.F hN).1 hcT a b, ?_⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (cycZ ℚ Ω l a), mul_inv_cancel,
      one_mul, mul_inv_cancel, one_pow]
    exact one_mem _
  have hreal : ∀ (φ : Ω →+* ℂ) (σ : G ℚ Ω), NumberField.ComplexEmbedding.IsConj φ σ → σ ∈ Hm := by
    intro φ σ hσ
    have hφσ : ∀ x, φ (σ x) = starRingEnd ℂ (φ x) := hσ.eq
    have hsq : σ * σ = 1 := by
      ext x
      apply φ.injective
      rw [AlgEquiv.mul_apply, hφσ, hφσ, Complex.conj_conj, AlgEquiv.one_apply]
    rw [hHm]
    constructor
    · rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply φ.injective
      rw [hφσ]
      have h1 := NumberField.ComplexEmbedding.isReal_iff.1
        (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp T.F.val.toRingHom))
      have h2 := RingHom.congr_fun h1 ⟨x, hx⟩
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at h2
      exact h2
    · have h2 : cycZ ℚ Ω l σ ^ 2 = 1 := by rw [sq, ← map_mul, hsq, map_one]
      obtain ⟨r, hr⟩ := hlp.even_sub_one hl2
      rw [hr, ← two_mul, pow_mul, h2, one_pow]
      exact one_mem _
  obtain ⟨F', hF'fix, hF'nf, hF'real, hF'ab⟩ := le_field Hm hopen hcomm hreal
  haveI := hF'nf
  haveI := hF'real
  haveI := hF'ab
  have hpowmem : ∀ g ∈ T.F.fixingSubgroup, g ^ l ^ m ∈ F'.fixingSubgroup := by
    intro g hg
    rw [hF'fix, hHm]
    refine ⟨pow_mem hg _, ?_⟩
    rw [map_pow, ← pow_mul, mul_comm (l ^ m), pow_mul]
    exact le_pow _ m
  have hg0mem : resQ T.F T.g0 ∈ T.F.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => T.g0.commutes ⟨x, hx⟩
  let g0' : G F' Ω := IntermediateField.fixingSubgroupEquiv F' ⟨_, hpowmem _ hg0mem⟩
  have hK : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → Dec A ≤ T.K.fixingSubgroup :=
    fun A hA => ho.split l hD.l_mem A hA
  obtain ⟨T', hpr, hKK, hFF, hg0⟩ := mkTower D hD T.pr T.K F' T.degK hK g0'
  have hfixT' : T'.F.fixingSubgroup = Hm := by rw [hFF, hF'fix]
  refine ⟨T', m, ⟨hpr, hKK, ?_, ⟨m, ?_⟩, ⟨m, ?_⟩⟩, ?_, ?_, ?_⟩
  · rw [hFF]
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup F', IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [hF'fix, hHm] at hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ.1 x hx
  · intro g hg
    rw [hFF]
    exact hpowmem g hg
  · rw [hg0]
    ext x
    simp [g0', IntermediateField.fixingSubgroupEquiv]
  · intro g
    rw [hfixT', hHm]
  · refine ⟨(l - 1) * mk, he, fun g => ?_⟩
    have hg : resQ T'.F g ∈ Hm := by
      rw [← hfixT']
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => g.commutes ⟨x, hx⟩
    rw [hHm] at hg
    have hmemU : resQ T'.F g ∈ U :=
      hm0 _ hg.1 (KStar.TotallyRealRoots.princ_anti hm0' (by rw [hχ']; exact hg.2))
    rw [MonoidHom.mem_ker, MonoidHom.pow_apply] at hmemU
    exact hmemU
  · show n ≤ Module.finrank ℚ T'.F
    rw [hFF]
    haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
    rw [← AlgHom.card ℚ F' Ω]
    let emb : Fin n → (F' →ₐ[ℚ] Ω) := fun t => ((s ^ (t : ℕ) : G ℚ Ω) : Ω →ₐ[ℚ] Ω).comp F'.val
    have key : ∀ a b : ℕ, a < b → b < n →
        ((s ^ a : G ℚ Ω) : Ω →ₐ[ℚ] Ω).comp F'.val = ((s ^ b : G ℚ Ω) : Ω →ₐ[ℚ] Ω).comp F'.val → False := by
      intro a b hab hbn heq
      apply hmt (b - a) (by omega) (by omega)
      have hmem : s ^ (b - a) ∈ F'.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have h1 := AlgHom.congr_fun heq ⟨x, hx⟩
        change (s ^ a) x = (s ^ b) x at h1
        have hb : s ^ b = s ^ a * s ^ (b - a) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hb, AlgEquiv.mul_apply] at h1
        exact ((s ^ a).injective h1).symm
      rw [hF'fix, hHm] at hmem
      rw [hχ']
      exact hmem.2
    have hinj : Function.Injective emb := by
      intro a b hab
      rcases lt_trichotomy (a : ℕ) b with h | h | h
      · exact (key a b h b.2 hab).elim
      · exact Fin.ext h
      · exact (key b a h a.2 hab.symm).elim
    have := Fintype.card_le_of_injective emb hinj
    simpa using this
end UpperTheory.V.Ws
