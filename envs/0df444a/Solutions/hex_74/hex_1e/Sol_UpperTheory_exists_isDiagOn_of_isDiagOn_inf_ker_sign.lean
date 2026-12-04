-- Prove2me | solution 1 for UpperTheory.exists_isDiagOn_of_isDiagOn_inf_ker_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:55:06.436539+00:00
-- url     : https://prove2.me/submissions/81209252-1614-442b-a2da-878dc73bfa85

import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_dd.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsIsDiagOnOfIsDiagOnInfKerSign
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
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
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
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
open Matrix UpperTheory.V
private theorem exists_char {Γ k : Type} [Group Γ] [Field k] (η : Γ →* ℤˣ) (Φ : Γ →* kˣ) (s : Γ) (hs : η s = -1)
    (x : k) (hx : x * x = (Φ s : k) * Φ s) :
    ∃ χ : Γ →* kˣ, (∀ g, η g = 1 → χ g = Φ g) ∧ (χ s : k) = x := by
  have hΦ : (Φ s : k) ≠ 0 := (Φ s).ne_zero
  have hsq : (x / Φ s) * (x / Φ s) = 1 := by
    rw [div_mul_div_comm, hx, div_self (mul_ne_zero hΦ hΦ)]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact ⟨Φ, fun g _ => rfl, ((div_eq_one_iff_eq hΦ).mp h).symm⟩
  · refine ⟨Φ * (Units.map (Int.castRingHom k).toMonoidHom).comp η, fun g hg => by simp [hg], ?_⟩
    rw [div_eq_iff hΦ] at h
    simp [hs, h]
private theorem diag_sq {k : Type} [Field k] [CharZero k] (S : Matrix (Fin 2) (Fin 2) k) (a : k) (ha : a ≠ 0)
    (hS : S * S = Matrix.diagonal fun _ => a * a) :
    ∃ (P : GL (Fin 2) k) (x : Fin 2 → k), (∀ i, x i * x i = a * a) ∧
      (P : Matrix (Fin 2) (Fin 2) k) * S = Matrix.diagonal x * P := by
  have e : ∀ i j, (S * S) i j = (Matrix.diagonal fun _ : Fin 2 => a * a) i j := fun i j => by rw [hS]
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at e00 e01 e10 e11
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  by_cases hr : S 1 0 = 0
  · by_cases hq : S 0 1 = 0
    · refine ⟨1, ![S 0 0, S 1 1], ?_, ?_⟩
      · intro i
        fin_cases i
        · simp
          linear_combination e00 - S 1 0 * hq
        · simp
          linear_combination e11 - S 0 1 * hr
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [hq, hr]
    · have ht : S 1 1 = -S 0 0 := by
        have : S 0 1 * (S 0 0 + S 1 1) = 0 := by linear_combination e01
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hq
        · linear_combination h
      have hp2 : S 0 0 * S 0 0 = a * a := by linear_combination e00 - S 0 1 * hr
      have hp : S 0 0 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hp2
        exact mul_ne_zero ha ha hp2.symm
      have hd : Matrix.det !![2 * S 0 0, S 0 1; 0, 1] ≠ 0 := by
        rw [Matrix.det_fin_two_of]
        simpa using mul_ne_zero h2 hp
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, ![S 0 0, -S 0 0], ?_, ?_⟩
      · intro i
        fin_cases i <;> simpa using hp2
      · show !![2 * S 0 0, S 0 1; 0, 1] * S = Matrix.diagonal ![S 0 0, -S 0 0] * !![2 * S 0 0, S 0 1; 0, 1]
        ext i j
        fin_cases i <;> fin_cases j
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination S 0 1 * hr
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination S 0 1 * ht
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination hr
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          linear_combination ht
  · have ht : S 1 1 = -S 0 0 := by
      have : S 1 0 * (S 0 0 + S 1 1) = 0 := by linear_combination e10
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hr
      · linear_combination h
    have hd : Matrix.det !![S 1 0, a - S 0 0; S 1 0, -a - S 0 0] ≠ 0 := by
      rw [Matrix.det_fin_two_of]
      have : S 1 0 * (-a - S 0 0) - (a - S 0 0) * S 1 0 = -(2 * (a * S 1 0)) := by ring
      rw [this, neg_ne_zero]
      exact mul_ne_zero h2 (mul_ne_zero ha hr)
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, ![a, -a], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · show !![S 1 0, a - S 0 0; S 1 0, -a - S 0 0] * S = Matrix.diagonal ![a, -a] * !![S 1 0, a - S 0 0; S 1 0, -a - S 0 0]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination e00 + (a - S 0 0) * ht
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination e00 + (-a - S 0 0) * ht
private theorem diag_ext {Γ k : Type} [Group Γ] [Field k] (H : Subgroup Γ) (η : Γ →* ℤˣ) (W : Γ →* GL (Fin 2) k)
    (χ : Fin 2 → Γ →* kˣ) (g : GL (Fin 2) k) (s : Γ) (hsH : s ∈ H) (hs : η s = -1)
    (h0 : ∀ t ∈ H, η t = 1 → ((g * W t * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      Matrix.diagonal fun i => (χ i t : k))
    (h1 : ((g * W s * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = Matrix.diagonal fun i => (χ i s : k)) :
    Af.IsDiagOn W H χ := by
  refine ⟨g, fun t ht => ?_⟩
  rcases Int.units_eq_one_or (η t) with h | h
  · exact h0 t ht h
  · have hu : s⁻¹ * t ∈ H := H.mul_mem (H.inv_mem hsH) ht
    have hη : η (s⁻¹ * t) = 1 := by simp [hs, h]
    have key : g * W t * g⁻¹ = (g * W s * g⁻¹) * (g * W (s⁻¹ * t) * g⁻¹) := by
      rw [map_mul, map_inv]; group
    rw [key, Units.val_mul, h1, h0 _ hu hη, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
end

set_option autoImplicit false
open Matrix UpperTheory.V
namespace UpperTheory
theorem _root_.solution :
    ∀ {Γ k : Type} [Group Γ] [Field k] [CharZero k] (H : Subgroup Γ) (η : Γ →* ℤˣ) (W : Γ →* GL (Fin 2) k) (Ψ : Γ →* kˣ), Af.IsDiagOn W (H ⊓ η.ker) ![Ψ, Ψ⁻¹] → ∃ χ : Fin 2 → Γ →* kˣ, (∀ i g, Ψ g = 1 → η g = 1 → χ i g = 1) ∧ Af.IsDiagOn W H χ := by
  intro Γ k _ _ _ H η W Ψ hD
  obtain ⟨g, hg⟩ := hD
  by_cases hex : ∃ s ∈ H, η s = -1
  swap
  · push_neg at hex
    refine ⟨![Ψ, Ψ⁻¹], ?_, g, fun t ht => hg t ⟨ht, MonoidHom.mem_ker.mpr ?_⟩⟩
    · intro i x hΨ _
      fin_cases i <;> simp [hΨ]
    · rcases Int.units_eq_one_or (η t) with h | h
      · exact h
      · exact absurd h (hex t ht)
  obtain ⟨s, hsH, hs⟩ := hex
  have hmul : ∀ a b : Γ, ((g * W (a * b) * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
      ((g * W a * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *
        ((g * W b * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) := by
    intro a b
    rw [← Units.val_mul, map_mul]
    congr 1
    group
  have hconj : ∀ (φ : Γ →* kˣ) (t : Γ), φ (s * t * s⁻¹) = φ t := by
    intro φ t
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have hmemk : ∀ t, t ∈ H ⊓ η.ker ↔ t ∈ H ∧ η t = 1 := fun t => by
    simp [Subgroup.mem_inf, MonoidHom.mem_ker]
  have hss : s * s ∈ H ⊓ η.ker := (hmemk _).mpr ⟨H.mul_mem hsH hsH, by rw [map_mul, hs]; decide⟩
  have hcomm : ∀ t ∈ H ⊓ η.ker, ((g * W s * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *
      Matrix.diagonal (fun i => ((![Ψ, Ψ⁻¹] i t : kˣ) : k)) =
      Matrix.diagonal (fun i => ((![Ψ, Ψ⁻¹] i t : kˣ) : k)) *
        ((g * W s * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) := by
    intro t ht
    obtain ⟨htH, htk⟩ := (hmemk t).mp ht
    have hm : s * t * s⁻¹ ∈ H ⊓ η.ker :=
      (hmemk _).mpr ⟨H.mul_mem (H.mul_mem hsH htH) (H.inv_mem hsH), by simp [htk]⟩
    have e2 := hg _ hm
    simp only [hconj] at e2
    conv_rhs => rw [← e2]
    rw [← hg t ht, ← hmul, ← hmul, inv_mul_cancel_right]
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin 2) (Fin 2) k,
      ((g * W s * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = S := ⟨_, rfl⟩
  have hSS : S * S = Matrix.diagonal (fun i => ((![Ψ, Ψ⁻¹] i (s * s) : kˣ) : k)) := by
    rw [← hS, ← hmul, hg _ hss]
  by_cases hdist : ∃ t ∈ H ⊓ η.ker, ((Ψ t : kˣ) : k) ≠ (((Ψ⁻¹) t : kˣ) : k)
  · obtain ⟨t0, ht0, hne⟩ := hdist
    have hc := hcomm t0 ht0
    rw [hS] at hc
    have c01 := congrFun (congrFun hc 0) 1
    have c10 := congrFun (congrFun hc 1) 0
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at c01 c10
    have h01 : S 0 1 = 0 := by
      have : S 0 1 * (((Ψ t0 : kˣ) : k) - (((Ψ⁻¹) t0 : kˣ) : k)) = 0 := by linear_combination -c01
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    have h10 : S 1 0 = 0 := by
      have : S 1 0 * (((Ψ t0 : kˣ) : k) - (((Ψ⁻¹) t0 : kˣ) : k)) = 0 := by linear_combination c10
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    have d0 := congrFun (congrFun hSS 0) 0
    have d1 := congrFun (congrFun hSS 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply_eq, h01, h10, mul_zero,
      add_zero, zero_mul, zero_add, map_mul, Units.val_mul] at d0 d1
    have hxi : ∀ i, S i i * S i i = ((![Ψ, Ψ⁻¹] i s : kˣ) : k) * ((![Ψ, Ψ⁻¹] i s : kˣ) : k) := by
      intro i
      fin_cases i
      · exact d0
      · exact d1
    choose χ hχ1 hχ2 using fun i => exists_char η (![Ψ, Ψ⁻¹] i) s hs (S i i) (hxi i)
    refine ⟨χ, ?_, diag_ext H η W χ g s hsH hs ?_ ?_⟩
    · intro i x hΨ hη
      rw [hχ1 i x hη]
      fin_cases i <;> simp [hΨ]
    · intro t htH htη
      rw [hg t ((hmemk t).mpr ⟨htH, htη⟩)]
      congr 1
      funext i
      rw [hχ1 i t htη]
    · rw [hS]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hχ2, h01, h10]
  · push_neg at hdist
    have hDt : ∀ t ∈ H ⊓ η.ker, Matrix.diagonal (fun i => ((![Ψ, Ψ⁻¹] i t : kˣ) : k)) =
        Matrix.diagonal (fun _ => ((Ψ t : kˣ) : k)) := by
      intro t ht
      congr 1
      funext i
      fin_cases i
      · rfl
      · exact (hdist t ht).symm
    have hSS' : S * S = Matrix.diagonal (fun _ => ((Ψ s : kˣ) : k) * ((Ψ s : kˣ) : k)) := by
      rw [hSS, hDt _ hss, map_mul, Units.val_mul]
    obtain ⟨P, x, hx, hP⟩ := diag_sq S _ (Ψ s).ne_zero hSS'
    choose χ hχ1 hχ2 using fun i => exists_char η Ψ s hs (x i) (hx i)
    have hconjP : ∀ t, (((P * g) * W t * (P * g)⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
        (P : Matrix (Fin 2) (Fin 2) k) * ((g * W t * g⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) *
          ((P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) := by
      intro t
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      group
    have hPinv : (P : Matrix (Fin 2) (Fin 2) k) * ((P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨χ, ?_, diag_ext H η W χ (P * g) s hsH hs ?_ ?_⟩
    · intro i y hΨ hη
      rw [hχ1 i y hη, hΨ]
    · intro t htH htη
      have ht : t ∈ H ⊓ η.ker := (hmemk t).mpr ⟨htH, htη⟩
      have hsc : (P : Matrix (Fin 2) (Fin 2) k) * Matrix.diagonal (fun _ => ((Ψ t : kˣ) : k)) =
          Matrix.diagonal (fun _ => ((Ψ t : kˣ) : k)) * (P : Matrix (Fin 2) (Fin 2) k) := by
        ext i j
        simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
      rw [hconjP, hg t ht, hDt t ht, hsc, mul_assoc, hPinv, mul_one]
      congr 1
      funext i
      rw [hχ1 i t htη]
    · rw [hconjP, hS, hP, mul_assoc, hPinv, mul_one]
      congr 1
      funext i
      rw [hχ2 i]
end UpperTheory
