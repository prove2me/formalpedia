-- Prove2me | solution 1 for UpperTheory.V.Pa.phEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:49:58.028343+00:00
-- url     : https://prove2.me/submissions/8ca52d39-bab8-4a00-9ef6-b78d39cf3964

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_b3.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_FinTwLc
import Definitions.hex_58.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_LcOfOpen
import Definitions.hex_e5.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_DdSumZero
import Definitions.hex_d9.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_AdicLC
import Definitions.hex_ab.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlSub
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
import Definitions.hex_cb.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_TwistedCocycleApplyOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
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
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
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
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_11.hex_e3.Thm_UpperTheory_V_Pa_adicLC
import Theorems.hex_d1.hex_65.Thm_UpperTheory_V_Pa_finAm
import Theorems.hex_53.hex_19.Thm_UpperTheory_V_Pa_finTw
import Theorems.hex_a6.hex_9b.Thm_UpperTheory_V_Pa_lc1
import Theorems.hex_cc.hex_35.Thm_UpperTheory_V_Pa_pl_props
import Theorems.hex_69.hex_68.Thm_UpperTheory_V_Pa_pl_sub
import Theorems.hex_e0.hex_bd.Thm_UpperTheory_V_Pa_rho1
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
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
section Abs
variable {K R M : Type} [Group K] [CommRing R] [Ring M] [Module R M] (ρ z : K → M) (χ : K → R)
  (h1 : ρ 1 = 1) (hm : ∀ g h, ρ (g * h) = ρ g * ρ h) (c1 : χ 1 = 1) (cm : ∀ g h, χ (g * h) = χ g * χ h)
  (hz : ∀ g h, z (g * h) = z g + χ g • (ρ g * z h * ρ g⁻¹))
include h1 c1 hz in
private theorem twisted_cocycle_apply_one : z 1 = 0 := by
  have h := hz 1 1
  simp only [mul_one, inv_one, h1, c1, one_smul, one_mul] at h
  simpa using h
private theorem tw_inv {N : Type} [Monoid N] (ρ : K → N) (h1 : ρ 1 = 1) (hm : ∀ g h, ρ (g * h) = ρ g * ρ h)
    {g : K} (hg : ρ g = 1) : ρ g⁻¹ = 1 := by
  have := hm g g⁻¹
  rw [mul_inv_cancel, h1, hg, one_mul] at this
  exact this.symm
include h1 hm hz in
private theorem tw_add {g : K} (hg : ρ g = 1) (hc : χ g = 1) (h : K) : z (g * h) = z g + z h := by
  rw [hz, hg, hc, tw_inv ρ h1 hm hg, one_smul, one_mul, mul_one]
include h1 hm c1 hz in
private theorem tw_pow {g : K} (hg : ρ g = 1) (hc : χ g = 1) (k : ℕ) : ρ (g ^ k) = 1 ∧ z (g ^ k) = k • z g := by
  induction k with
  | zero => exact ⟨by simpa using h1, by simpa using twisted_cocycle_apply_one (ρ := ρ) (z := z) (χ := χ) h1 c1 hz⟩
  | succ k ih =>
    obtain ⟨h1', h2'⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [pow_succ, hm, h1', hg, one_mul]
    · rw [pow_succ', tw_add (ρ := ρ) (z := z) (χ := χ) h1 hm hz hg hc, h2', succ_nsmul, add_comm]
include h1 hm c1 cm hz in
private theorem tw_U [TopologicalSpace K] (cρ : IsLocallyConstant ρ) (cχ : IsLocallyConstant χ)
    (cz : IsLocallyConstant z) :
    ∃ U : OpenNormalSubgroup K, ∀ g, g ∈ U ↔ ρ g = 1 ∧ χ g = 1 ∧ z g = 0 := by
  let S : Subgroup K :=
    { carrier := {g | ρ g = 1 ∧ χ g = 1 ∧ z g = 0}
      mul_mem' := by
        intro a b ha hb
        obtain ⟨ha1, ha2, ha3⟩ := ha
        obtain ⟨hb1, hb2, hb3⟩ := hb
        refine ⟨by rw [hm, ha1, hb1, one_mul], by rw [cm, ha2, hb2, one_mul], ?_⟩
        rw [tw_add (ρ := ρ) (z := z) (χ := χ) h1 hm hz ha1 ha2, ha3, hb3, add_zero]
      one_mem' := ⟨h1, c1, twisted_cocycle_apply_one (ρ := ρ) (z := z) (χ := χ) h1 c1 hz⟩
      inv_mem' := by
        intro a ha
        obtain ⟨ha1, ha2, ha3⟩ := ha
        refine ⟨tw_inv ρ h1 hm ha1, tw_inv χ c1 cm ha2, ?_⟩
        have e := tw_add (ρ := ρ) (z := z) (χ := χ) h1 hm hz ha1 ha2 a⁻¹
        rw [mul_inv_cancel, twisted_cocycle_apply_one (ρ := ρ) (z := z) (χ := χ) h1 c1 hz, ha3, zero_add] at e
        exact e.symm }
  have hSo : IsOpen (S : Set K) :=
    (cρ.isOpen_fiber 1).inter ((cχ.isOpen_fiber 1).inter (cz.isOpen_fiber 0))
  have hSn : S.Normal := by
    refine ⟨fun a ha b => ?_⟩
    obtain ⟨ha1, ha2, ha3⟩ := ha
    have r1 : ρ (b * a * b⁻¹) = 1 := by rw [hm, hm, ha1, mul_one, ← hm, mul_inv_cancel, h1]
    have r2 : χ (b * a * b⁻¹) = 1 := by rw [cm, cm, ha2, mul_one, ← cm, mul_inv_cancel, c1]
    refine ⟨r1, r2, ?_⟩
    have e1 : z (a * b⁻¹) = z b⁻¹ := by
      rw [tw_add (ρ := ρ) (z := z) (χ := χ) h1 hm hz ha1 ha2, ha3, zero_add]
    rw [mul_assoc, hz, e1, ← hz, mul_inv_cancel, twisted_cocycle_apply_one (ρ := ρ) (z := z) (χ := χ) h1 c1 hz]
  exact ⟨⟨⟨S, hSo⟩, hSn⟩, fun g => Iff.rfl⟩
end Abs
private theorem tw_lc {Γ R : Type} [TopologicalSpace Γ] {n : ℕ} (f : Γ → Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, IsLocallyConstant fun g => f g i j) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hx : ∀ᶠ y in nhds x, ∀ i j, f y i j = f x i j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact (IsLocallyConstant.iff_eventually_eq _).mp (h i j) x
  filter_upwards [hx] with y hy
  exact Matrix.ext hy
private theorem tw_core {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (K P : Subgroup Γ) [P.Normal] (hK : IsOpen (K : Set Γ)) (hP : P ≤ K) :
    ∃ U : OpenNormalSubgroup Γ, P ≤ U.toSubgroup ∧ U.toSubgroup ≤ K := by
  have hKc : IsClosed (K : Set Γ) := K.isClosed_of_isOpen hK
  haveI : Finite (Γ ⧸ K) := K.quotient_finite_of_isOpen hK
  haveI : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (K.normalCore : Set Γ) :=
    K.normalCore.isOpen_of_isClosed_of_finiteIndex (K.normalCore_isClosed hKc)
  refine ⟨⟨⟨K.normalCore, hNo⟩, inferInstance⟩, ?_, ?_⟩
  · exact Subgroup.normal_le_normalCore.mpr hP
  · exact K.normalCore_le
private theorem pow_mem_of_PL (l : ℕ) {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (H : Subgroup Γ) (V : Set Γ) (hV : IsOpen V) (hle : (PL l H : Set Γ) ⊆ V) : ∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ V := by
  classical
  intro h hh
  have hc : IsCompact (Vᶜ) := hV.isClosed_compl.isCompact
  obtain ⟨u, hu⟩ := hc.elim_finite_subfamily_closed
    (fun i : {U : OpenNormalSubgroup Γ // ∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ U} => (i.1.toSubgroup : Set Γ))
    (fun i => Subgroup.isClosed_of_isOpen _ i.1.isOpen') (by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hy hall
      apply hy
      apply hle
      simp only [PL, SetLike.mem_coe, Subgroup.mem_iInf]
      intro U hU
      exact hall ⟨U, hU⟩)
  let e : {U : OpenNormalSubgroup Γ // ∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ U} → ℕ := fun i => (i.2 h hh).choose
  refine ⟨u.sup e, ?_⟩
  by_contra hn
  have hmem : h ^ l ^ u.sup e ∈ Vᶜ ∩ ⋂ i ∈ u, (i.1.toSubgroup : Set Γ) := by
    refine ⟨hn, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    have hle' : e i ≤ u.sup e := Finset.le_sup hi
    have hpow : l ^ u.sup e = l ^ e i * l ^ (u.sup e - e i) := by rw [← pow_add, Nat.add_sub_cancel' hle']
    rw [SetLike.mem_coe, hpow, pow_mul]
    exact Subgroup.pow_mem _ (i.2 h hh).choose_spec _
  rw [hu] at hmem
  exact hmem
private theorem epM_mul {X : Type} [CommRing X] {g n : ℕ} (Z : Fin g → Matrix (Fin n) (Fin n) X) :
    DD.epM Z * DD.epM Z = 0 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  ext <;> simp [DD.epM]
private theorem one_add_pow {S : Type} [Ring S] (E : S) (h : E * E = 0) (k : ℕ) : (1 + E) ^ k = 1 + k • E := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, h, smul_zero, mul_one, one_mul, add_zero, succ_nsmul]
    abel
private theorem rho1_pow_eq_one_pro_l (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (n : ℕ) (x : NP G0.frame n)
    (k : Kap x) (m : ℕ) (hPL : ∀ g : G0.G₀, (g : G0.Γ) ∈ PL l T.H.toSubgroup → x.ρ g = 1) (g : G0.G₀)
    (hg : (g : G0.Γ) ∈ T.H) : ∃ e : ℕ, k.ρ1 (x.Am m) (g ^ l ^ e) = 1 := by
  have hlc : IsLocallyConstant fun g : G0.G₀ => k.ρ1 (x.Am m) g := (lc1 l L G0 G0 (Glob.Hom.refl G0) n x k m).1
  have hr := rho1 l G0.frame n x k (x.Am m)
  have hpow : ∀ (g : G0.G₀) (j : ℕ), k.ρ1 (x.Am m) (g ^ j) = k.ρ1 (x.Am m) g ^ j := by
    intro g j
    induction j with
    | zero => simpa using hr.1
    | succ j ih => rw [pow_succ, hr.2.1, ih, pow_succ]
  have hlD : ∀ w : DD (x.Am m) k.g, l • w = 0 := (finAm l G0.frame n x m k.g).2.2.2.2.1
  have hkey : ∀ g0 : G0.G₀, x.ρ g0 = 1 → k.ρ1 (x.Am m) (g0 ^ l) = 1 := by
    intro g0 hρ
    have hρ1 : k.ρ1 (x.Am m) g0 = 1 + DD.epM (fun j => (k.κ j g0).map ⇑(algebraMap x.A (x.Am m))) := by
      simp [Kap.ρ1, NP.ρX, mat, hρ]
    rw [hpow, hρ1, one_add_pow _ (epM_mul _) l]
    have hz : l • DD.epM (fun j => (k.κ j g0).map ⇑(algebraMap x.A (x.Am m))) = 0 := by
      refine Matrix.ext fun a b => ?_
      rw [Matrix.smul_apply, hlD, Matrix.zero_apply]
    rw [hz, add_zero]
  let V : Set G0.Γ := Subtype.val '' {g : G0.G₀ | k.ρ1 (x.Am m) (g ^ l) = 1}
  have hVo : IsOpen V := G0.η_open.isOpenMap_subtype_val _
    ((hlc.comp_continuous (continuous_pow l)).isOpen_fiber 1)
  have hsub : (PL l T.H.toSubgroup : Set G0.Γ) ⊆ V := by
    intro γ hγ
    have hγH : γ ∈ T.H := (pl_props l G0.Γ T.H.toSubgroup T.H.isOpen').2.2.1 hγ
    have hγ0 : γ ∈ G0.η.ker := by rw [MonoidHom.mem_ker]; exact T.H_η γ hγH
    exact ⟨⟨γ, hγ0⟩, hkey _ (hPL ⟨γ, hγ0⟩ hγ), rfl⟩
  obtain ⟨e, he⟩ := pow_mem_of_PL l T.H.toSubgroup V hVo hsub g hg
  obtain ⟨g', hg'1, hg'2⟩ := he
  have hgg : g' = g ^ l ^ e := Subtype.ext (by rw [hg'2]; simp)
  refine ⟨e + 1, ?_⟩
  rw [pow_succ, pow_mul, ← hgg]
  exact hg'1
private theorem epsD_one (l : ℕ) [Fact l.Prime] (F : GFrame l) (n : ℕ) (x : NP F n)
    (k : Kap x) (m : ℕ) (g : F.Γ) (hg : PadicInt.toZMod ((F.ε g : ℤ_[l]ˣ) : ℤ_[l]) = 1) : epsD k (x.Am m) g = 1 := by
  set y : ℤ_[l] := ((F.ε g : ℤ_[l]ˣ) : ℤ_[l]) with hyd
  have hy : y - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
    rw [RingHom.mem_ker, map_sub, hg, map_one, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hy
  obtain ⟨u, hu⟩ := hy
  have hl : ∀ w : DD (x.Am m) k.g, l • w = 0 := (finAm l F n x m k.g).2.2.2.2.1
  have hy1 : y = 1 + u * l := by rw [hu]; ring
  unfold epsD
  rw [← hyd, hy1, map_add, map_one, map_add, map_one, map_mul, map_mul, map_natCast, map_natCast,
    ← nsmul_eq_mul', hl, add_zero]
private theorem epsD_am_eq_one_of_mem_frame_g' (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (x : NP G0.frame n)
    (k : Kap x) (m : ℕ) (s : G0.G₀) (hs : s ∈ G0.frame.G') : epsD k (x.Am m) (s : G0.Γ) = 1 := by
  have hs' : G0.frame.ε (s : G0.Γ) = 1 := MonoidHom.mem_ker.mp hs
  exact epsD_one l G0.frame n x k m (s : G0.Γ) (by rw [hs']; simp)
private theorem phEq_one (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (n : ℕ) (x : NP G0.frame n)
    (k : Kap x) (m : ℕ) (hPL : ∀ g : G0.G₀, (g : G0.Γ) ∈ PL l T.H.toSubgroup → x.ρ g = 1)
    (z : G0.G₀ → Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)) (cz : IsLocallyConstant z)
    (hz : ∀ g h : G0.G₀, z (g * h) = z g + epsD k (x.Am m) g • (k.ρ1 (x.Am m) g * z h * k.ρ1 (x.Am m) g⁻¹))
    (j : Fin T.q) : ∀ᶠ N in atTop, k.ρ1 (x.Am m) ((T.h N).p₀ (T.ph N j)) = k.ρ1 (x.Am m) (T.sg j) ∧
      epsD k (x.Am m) ((T.h N).p (T.ph N j)) = 1 ∧ z ((T.h N).p₀ (T.ph N j)) = z (T.sg j) := by
  have hr := rho1 l G0.frame n x k (x.Am m)
  have hlD : ∀ w : DD (x.Am m) k.g, l • w = 0 := (finAm l G0.frame n x m k.g).2.2.2.2.1
  let ρ' : G0.G₀ → Matrix (Fin n) (Fin n) (DD (x.Am m) k.g) := fun g => k.ρ1 (x.Am m) g
  let χ : G0.G₀ → DD (x.Am m) k.g := fun g => epsD k (x.Am m) (g : G0.Γ)
  have h1 : ρ' 1 = 1 := hr.1
  have hm : ∀ g h, ρ' (g * h) = ρ' g * ρ' h := hr.2.1
  have c1 : χ 1 = 1 := by simp [χ, epsD]
  have cm : ∀ g h, χ (g * h) = χ g * χ h := by
    intro g h
    simp [χ, epsD, map_mul]
  have cρ : IsLocallyConstant ρ' := (lc1 l L G0 G0 (Glob.Hom.refl G0) n x k m).1
  have cχ : IsLocallyConstant χ :=
    ((lc1 l L G0 G0 (Glob.Hom.refl G0) n x k m).2.1).comp_continuous continuous_subtype_val
  obtain ⟨U, hU⟩ := tw_U (ρ := ρ') (z := z) (χ := χ) h1 hm c1 cm hz cρ cχ cz
  have hHk : T.H.toSubgroup ≤ G0.η.ker := fun g hg => T.H_η g hg
  have hχH : ∀ h : G0.G₀, (h : G0.Γ) ∈ T.H → χ h = 1 := fun h hh =>
    epsD_one l G0.frame n x k m (h : G0.Γ) (T.H_ε _ hh)
  have hcond : ∀ h : G0.G₀, (h : G0.Γ) ∈ T.H → ∃ e : ℕ, h ^ l ^ e ∈ U := by
    intro h hh
    obtain ⟨e, he⟩ := rho1_pow_eq_one_pro_l l L G0 T n x k m hPL h hh
    have hmem : ∀ j : ℕ, ((h ^ j : G0.G₀) : G0.Γ) ∈ T.H := fun j => by
      rw [Subgroup.coe_pow]
      exact Subgroup.pow_mem _ hh j
    have hc1 : χ (h ^ l ^ e) = 1 := hχH _ (hmem _)
    obtain ⟨hp1, hp2⟩ := tw_pow (ρ := ρ') (z := z) (χ := χ) h1 hm c1 hz he hc1 l
    refine ⟨e + 1, (hU _).mpr ⟨?_, hχH _ (hmem _), ?_⟩⟩
    · rw [pow_succ, pow_mul]
      exact hp1
    · rw [pow_succ, pow_mul, hp2]
      exact Matrix.ext fun a b => by rw [Matrix.smul_apply, hlD, Matrix.zero_apply]
  haveI hPn : (PL l T.H.toSubgroup).Normal := (pl_props l G0.Γ T.H.toSubgroup T.H.isOpen').1
  let K' : Subgroup G0.Γ := U.toSubgroup.map G0.η.ker.subtype
  have hK'o : IsOpen (K' : Set G0.Γ) := by
    rw [Subgroup.coe_map]
    exact G0.η_open.isOpenMap_subtype_val _ U.isOpen'
  have hPK : PL l T.H.toSubgroup ≤ K' := by
    intro γ hγ
    have hγH : γ ∈ T.H := (pl_props l G0.Γ T.H.toSubgroup T.H.isOpen').2.2.1 hγ
    have hγ0 : γ ∈ G0.η.ker := hHk hγH
    have hu : (⟨γ, hγ0⟩ : G0.G₀) ∈ U :=
      pl_sub l G0.Γ T.H.toSubgroup G0.η.ker G0.η_open hHk U hcond ⟨γ, hγ0⟩ hγ
    exact Subgroup.mem_map.mpr ⟨_, hu, rfl⟩
  obtain ⟨W, hPW, hWK⟩ := tw_core K' (PL l T.H.toSubgroup) hK'o hPK
  have hsg : χ (T.sg j) = 1 := epsD_am_eq_one_of_mem_frame_g' l L G0 n x k m (T.sg j) (T.sg_mem j)
  filter_upwards [T.ph_lim W j hPW] with N hN
  obtain ⟨u, huU, hu⟩ := Subgroup.mem_map.mp (hWK hN)
  obtain ⟨hu1, hu2, hu3⟩ := (hU u).mp huU
  have ha : (T.h N).p₀ (T.ph N j) = u * T.sg j := by
    apply Subtype.ext
    rw [Subgroup.coe_mul]
    change (T.h N).p (T.ph N j) = (u : G0.Γ) * (T.sg j : G0.Γ)
    change (u : G0.Γ) = _ at hu
    rw [hu, inv_mul_cancel_right]
  have hpa : (T.h N).p (T.ph N j) = (((T.h N).p₀ (T.ph N j) : G0.G₀) : G0.Γ) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [ha]
    change ρ' (u * T.sg j) = ρ' (T.sg j)
    rw [hm, hu1, one_mul]
  · rw [hpa, ha]
    change χ (u * T.sg j) = 1
    rw [cm, hu2, one_mul, hsg]
  · rw [ha, tw_add (ρ := ρ') (z := z) (χ := χ) h1 hm hz hu1 hu2, hu3, zero_add]
end

set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (m : ℕ), PhiCond G0.Γ l → (∀ g : G0.G₀, (g : G0.Γ) ∈ PL l T.H.toSubgroup → x.ρ g = 1) → ∀ᶠ N in atTop, ∀ j, k.ρ1 (x.Am m) ((T.h N).p₀ (T.ph N j)) = k.ρ1 (x.Am m) (T.sg j) ∧ epsD k (x.Am m) ((T.h N).p (T.ph N j)) = 1 ∧ ∀ z ∈ TwZ k (x.Am m), z ((T.h N).p₀ (T.ph N j)) = z (T.sg j) := by
  intro l _ L G0 T n x k m hphi hPL
  have hfin := finTw l L G0 n x k m hphi
  have ht : (algebraMap x.A (DD (x.Am m) k.g)) x.t ^ m = 0 := (finAm l G0.frame n x m k.g).2.2.2.2.2.2.1
  have hz0 := phEq_one l L G0 T n x k m hPL (fun _ => 0) (IsLocallyConstant.const 0) (by intro g h; simp)
  have hzs : ∀ z ∈ TwZ k (x.Am m), ∀ j, ∀ᶠ N in atTop, z ((T.h N).p₀ (T.ph N j)) = z (T.sg j) := by
    intro z hz j
    obtain ⟨_, hcont, hcoc, _⟩ := hz
    have cz : IsLocallyConstant z := tw_lc z (fun i j' => (adicLC _ _ _ m _ ht).mp (hcont i j'))
    exact (phEq_one l L G0 T n x k m hPL z cz hcoc j).mono fun N h => h.2.2
  have e1 : ∀ᶠ N in atTop, ∀ j, k.ρ1 (x.Am m) ((T.h N).p₀ (T.ph N j)) = k.ρ1 (x.Am m) (T.sg j) ∧
      epsD k (x.Am m) ((T.h N).p (T.ph N j)) = 1 :=
    Filter.eventually_all.mpr fun j => (hz0 j).mono fun N h => ⟨h.1, h.2.1⟩
  have e2 : ∀ᶠ N in atTop, ∀ j, ∀ z ∈ TwZ k (x.Am m), z ((T.h N).p₀ (T.ph N j)) = z (T.sg j) :=
    Filter.eventually_all.mpr fun j => (Filter.eventually_all_finite hfin).mpr fun z hz => hzs z hz j
  filter_upwards [e1, e2] with N h1 h2 j
  exact ⟨(h1 j).1, (h1 j).2, h2 j⟩
end UpperTheory.V.Pa
