-- Prove2me | solution 1 for UpperTheory.inertia_eigenvector_extends_of_distinct_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:40:33.660573+00:00
-- url     : https://prove2.me/submissions/4b8ab3dd-7ec5-4fe0-9617-3167267f011b

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_bb.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_InertiaEigenvectorExtendsOfDistinctCharacters
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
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
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ca.hex_f3.Thm_GlobalTheory_Pst_DpstMap_wdLin_mk
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_da.hex_be.Thm_GlobalTheory_SignBasis_apply_eq_smul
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_f7.hex_b2.Thm_UpperTheory_V_Af_Wd_ops_none
import Theorems.hex_d1.hex_d1.Thm_UpperTheory_V_Af_Wd_ops_some
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] GlobalTheory.Pst.DpstMap.wdLin_mk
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
attribute [local simp] UpperTheory.V.Af.Wd.ops_none
attribute [local simp] UpperTheory.V.Af.Wd.ops_some
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.WeilDeligne GlobalTheory.Pst Polynomial Module Matrix UpperTheory.V.W UpperTheory.V.Hi
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory
theorem _root_.solution :
    ∀ {Γ I W : Type} [Group Γ] [Group I] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {n : ℕ} (i : I →* Γ) (ρ : Γ →* Module.End ℂ W) (μ : Fin n → Γ →* ℂˣ), (∀ σ s, ∃ t, σ * i s = i t * σ) → (Set.range fun s => ρ (i s)).Finite → (∀ σ, (ρ σ).charpoly = ∏ j, (X - C (μ j σ : ℂ))) → (∀ j k, j ≠ k → ∃ s, μ j (i s) ≠ μ k (i s)) → (∀ N : Module.End ℂ W, IsNilpotent N → (∀ s, ρ (i s) * N = N * ρ (i s)) → N = 0) ∧ ∀ j, (∃ y : W, y ≠ 0 ∧ ∀ s, ρ (i s) y = (μ j (i s) : ℂ) • y) ∧ ∀ y : W, (∀ s, ρ (i s) y = (μ j (i s) : ℂ) • y) → ∀ σ, ρ σ y = (μ j σ : ℂ) • y := by
  intro Γ I W _ _ _ _ _ n i ρ μ hnorm hfin hchar hdist
  classical
  have htr : ∀ σ, LinearMap.trace ℂ W (ρ σ) = ∑ j, (μ j σ : ℂ) := by
    intro σ
    have hs : (ρ σ).charpoly.Splits := by
      rw [hchar]
      exact Splits.prod (fun j _ => Splits.X_sub_C _)
    have hr := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun j => (μ j σ : ℂ))
    simp only [Multiset.map_map, Function.comp_def] at hr
    rw [Module.End.trace_eq_sum_roots_charpoly_of_splits hs, hchar, Finset.prod_eq_multiset_prod, hr,
      Finset.sum_eq_multiset_sum]
  have hK : ∀ u : I, ρ (i u) = 1 → ∀ k, μ k (i u) = 1 := by
    intro u hu k
    have hroot : (ρ (i u)).charpoly.IsRoot (μ k (i u) : ℂ) := by
      rw [hchar, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
    obtain ⟨v, hv⟩ := hroot.exists_hasEigenvector
    have h1 := hv.apply_eq_smul
    rw [hu, Module.End.one_apply] at h1
    have h2 : ((μ k (i u) : ℂ) - 1) • v = 0 := by
      rw [sub_smul, ← h1, one_smul, sub_self]
    have h3 := (smul_eq_zero.mp h2).resolve_right hv.2
    ext
    simpa [sub_eq_zero] using h3
  have hK' : ∀ s s' : I, ρ (i s) = ρ (i s') → ∀ k, μ k (i s) = μ k (i s') := by
    intro s s' h k
    have h1 : ρ (i (s'⁻¹ * s)) = 1 := by
      rw [map_mul, map_mul, h, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    have h2 := hK _ h1 k
    rw [map_mul, map_mul, map_inv, map_inv] at h2
    exact (inv_mul_eq_one.mp h2).symm
  set U : I →* (Module.End ℂ W)ˣ := (ρ.comp i).toHomUnits with hU
  have hUval : ∀ s, ((U s : (Module.End ℂ W)ˣ) : Module.End ℂ W) = ρ (i s) := fun s => rfl
  have hKU : ∀ s s', U s = U s' → ∀ k, μ k (i s) = μ k (i s') :=
    fun s s' h k => hK' s s' (by rw [← hUval, ← hUval, h]) k
  have hfinU : (Set.range U).Finite := by
    refine (hfin.preimage (Function.Injective.injOn (fun a b h => Units.ext h))).subset ?_
    rintro x ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  haveI : Finite U.range := hfinU.to_subtype
  letI : Fintype U.range := Fintype.ofFinite _
  have hpre0 : ∀ h : U.range, ∃ s, U s = h := fun h => h.2
  choose pre hpre using hpre0
  have hpreval : ∀ h : U.range, (((h : (Module.End ℂ W)ˣ)) : Module.End ℂ W) = ρ (i (pre h)) := by
    intro h
    rw [← hUval, hpre]
  let ψ : Fin n → U.range →* ℂˣ := fun k =>
    { toFun := fun h => μ k (i (pre h))
      map_one' := by
        have : U (pre 1) = U 1 := by rw [hpre, map_one]; rfl
        show μ k (i (pre 1)) = 1
        rw [hKU _ _ this k, map_one, map_one]
      map_mul' := fun a b => by
        have : U (pre (a * b)) = U (pre a * pre b) := by rw [map_mul, hpre, hpre, hpre]; rfl
        show μ k (i (pre (a * b))) = μ k (i (pre a)) * μ k (i (pre b))
        rw [hKU _ _ this k, map_mul, map_mul] }
  have hψ : ∀ k (h : U.range), ψ k h = μ k (i (pre h)) := fun k h => rfl
  have hψU : ∀ k s, ψ k ⟨U s, s, rfl⟩ = μ k (i s) := fun k s => hKU _ _ (hpre _) k
  have horth : ∀ k m, ∑ h : U.range, (((ψ m * (ψ k)⁻¹) h : ℂˣ) : ℂ) =
      if m = k then (Fintype.card U.range : ℂ) else 0 := by
    intro k m
    split_ifs with hmk
    · subst hmk
      simp
    · let φ : U.range →* ℂ := (Units.coeHom ℂ).comp (ψ m * (ψ k)⁻¹)
      have hφ : φ ≠ 1 := by
        intro h1
        obtain ⟨s, hs⟩ := hdist m k hmk
        apply hs
        have h2 := DFunLike.congr_fun h1 ⟨U s, s, rfl⟩
        have h3 : ((ψ m * (ψ k)⁻¹) ⟨U s, s, rfl⟩ : ℂˣ) = 1 := Units.ext h2
        rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one, hψU, hψU] at h3
        exact h3
      exact sum_hom_units_eq_zero φ hφ
  let P : Fin n → Module.End ℂ W := fun k =>
    ∑ h : U.range, ((((ψ k)⁻¹ h : ℂˣ)) : ℂ) • (((h : (Module.End ℂ W)ˣ)) : Module.End ℂ W)
  let E : Fin n → W → Prop := fun k y => ∀ s, ρ (i s) y = (μ k (i s) : ℂ) • y
  have hcard0 : (Fintype.card U.range : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hact : ∀ k y, E k y → ∀ h : U.range,
      ((h : (Module.End ℂ W)ˣ) : Module.End ℂ W) y = (ψ k h : ℂ) • y := by
    intro k y hy h
    rw [hpreval, hy, hψ]
  have hPE : ∀ k y, E k y → ∀ m, P m y = if m = k then (Fintype.card U.range : ℂ) • y else 0 := by
    intro k y hy m
    have h1 : P m y = (∑ h : U.range, (((ψ k * (ψ m)⁻¹) h : ℂˣ) : ℂ)) • y := by
      simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, hact k y hy,
        smul_smul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [MonoidHom.mul_apply, Units.val_mul, mul_comm]
    rw [h1, horth m k]
    by_cases hmk : m = k
    · subst hmk
      simp
    · simp [hmk, Ne.symm hmk]
  have hPT : ∀ k s, ρ (i s) * P k = (μ k (i s) : ℂ) • P k := by
    intro k s
    let g : U.range := ⟨U s, s, rfl⟩
    let F : U.range → Module.End ℂ W := fun h' =>
      (((ψ k)⁻¹ h' : ℂˣ) : ℂ) • ((h' : (Module.End ℂ W)ˣ) : Module.End ℂ W)
    have key : ∀ h : U.range, (((ψ k)⁻¹ h : ℂˣ) : ℂ) •
        (ρ (i s) * ((h : (Module.End ℂ W)ˣ) : Module.End ℂ W)) = (μ k (i s) : ℂ) • F (g * h) := by
      intro h
      have e1 : (((ψ k)⁻¹ (g * h) : ℂˣ) : ℂ) =
          (((ψ k g)⁻¹ : ℂˣ) : ℂ) * (((ψ k)⁻¹ h : ℂˣ) : ℂ) := by
        rw [MonoidHom.inv_apply, MonoidHom.inv_apply, map_mul, _root_.mul_inv_rev, Units.val_mul, mul_comm]
      have e2 : (((g * h : U.range) : (Module.End ℂ W)ˣ) : Module.End ℂ W) =
          ρ (i s) * ((h : (Module.End ℂ W)ˣ) : Module.End ℂ W) := rfl
      have e3 : (μ k (i s) : ℂ) * (((ψ k g)⁻¹ : ℂˣ) : ℂ) = 1 := by
        rw [show ψ k g = μ k (i s) from hψU k s, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      show _ = (μ k (i s) : ℂ) • ((((ψ k)⁻¹ (g * h) : ℂˣ) : ℂ) •
        (((g * h : U.range) : (Module.End ℂ W)ˣ) : Module.End ℂ W))
      rw [e1, e2, smul_smul, ← mul_assoc, e3, one_mul]
    calc ρ (i s) * P k = ∑ h : U.range, (((ψ k)⁻¹ h : ℂˣ) : ℂ) •
          (ρ (i s) * ((h : (Module.End ℂ W)ˣ) : Module.End ℂ W)) := by
          simp only [P, Finset.mul_sum, mul_smul_comm]
      _ = ∑ h : U.range, (μ k (i s) : ℂ) • F (g * h) := Finset.sum_congr rfl fun h _ => key h
      _ = (μ k (i s) : ℂ) • ∑ h : U.range, F h := by
          rw [← Finset.smul_sum]
          congr 1
          exact Equiv.sum_comp (Equiv.mulLeft g) F
  have htrP : ∀ k, LinearMap.trace ℂ W (P k) = (Fintype.card U.range : ℂ) := by
    intro k
    simp only [P, map_sum, map_smul, hpreval, htr, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ m, ∑ h : U.range, (((ψ k)⁻¹ h : ℂˣ) : ℂ) * (μ m (i (pre h)) : ℂ) =
        if m = k then (Fintype.card U.range : ℂ) else 0 := by
      intro m
      rw [← horth k m]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [MonoidHom.mul_apply, Units.val_mul, mul_comm, ← hψ]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hPne : ∀ k, ∃ w, P k w ≠ 0 := by
    intro k
    by_contra hcon
    push_neg at hcon
    have h1 : P k = 0 := LinearMap.ext hcon
    have h2 := htrP k
    rw [h1, map_zero] at h2
    exact hcard0 h2.symm
  choose w hw using hPne
  have hPzE : ∀ k z, E k (P k z) := by
    intro k z s
    rw [← Module.End.mul_apply, hPT k s]
    rfl
  let yv : Fin n → W := fun k => P k (w k)
  have hyvE : ∀ k, E k (yv k) := fun k => hPzE k (w k)
  have hPE' : ∀ j k, P j (yv k) = if j = k then (Fintype.card U.range : ℂ) • yv k else 0 :=
    fun j k => hPE k (yv k) (hyvE k) j
  have hli : LinearIndependent ℂ yv := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrArg (P j) hg
    rw [map_sum, map_zero] at h1
    simp only [map_smul, hPE', smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    rw [smul_smul] at h1
    have h2 := (smul_eq_zero.mp h1).resolve_right (hw j)
    exact (mul_eq_zero.mp h2).resolve_right hcard0
  have hdim : Module.finrank ℂ W = n := by
    rw [← LinearMap.charpoly_natDegree (ρ 1), hchar 1]
    rw [Polynomial.natDegree_finset_prod_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank' yv hli (by rw [Fintype.card_fin, hdim])
  have hb : ∀ k, b k = yv k := fun k => by simp [b]
  have hspan : ∀ k y, E k y → y = b.repr y k • yv k := by
    intro k y hy
    have hsum := b.sum_repr y
    have hzero : ∀ m, m ≠ k → b.repr y m = 0 := by
      intro m hm
      have h1 := congrArg (P m) hsum
      rw [map_sum] at h1
      simp only [map_smul, hb, hPE', smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true] at h1
      rw [hPE k y hy m, if_neg hm, smul_smul] at h1
      have h2 := (smul_eq_zero.mp h1).resolve_right (hw m)
      exact (mul_eq_zero.mp h2).resolve_right hcard0
    conv_lhs => rw [← hsum]
    rw [Finset.sum_eq_single k (fun m _ hm => by rw [hzero m hm, zero_smul]) (by simp), hb]
  refine ⟨?_, ?_⟩
  · intro N hN hcomm
    apply b.ext
    intro k
    rw [hb, LinearMap.zero_apply]
    have hNE : E k (N (yv k)) := by
      intro s
      rw [← Module.End.mul_apply, hcomm s, Module.End.mul_apply, hyvE k s, map_smul]
    set a := b.repr (N (yv k)) k with ha_def
    have ha : N (yv k) = a • yv k := hspan k _ hNE
    obtain ⟨p, hp⟩ := hN
    have hpow : ∀ q : ℕ, (N ^ q) (yv k) = a ^ q • yv k := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [pow_succ N q, Module.End.mul_apply, ha, map_smul, ih, smul_smul, pow_succ' a q, mul_comm]
    have h0 := hpow p
    rw [hp, LinearMap.zero_apply] at h0
    have ha0 : a ^ p = 0 := (smul_eq_zero.mp h0.symm).resolve_right (hw k)
    have ha00 : a = 0 := by
      by_contra hne
      exact pow_ne_zero p hne ha0
    rw [ha, ha00, zero_smul]
  · intro j
    refine ⟨⟨yv j, hw j, hyvE j⟩, ?_⟩
    intro y hy σ
    have hpres : ∀ z, E j z → E j (ρ σ z) := by
      intro z hz s
      obtain ⟨t, ht⟩ := hnorm σ⁻¹ s
      have e1 : i s * σ = σ * i t := by
        calc i s * σ = σ * (σ⁻¹ * i s) * σ := by group
          _ = σ * (i t * σ⁻¹) * σ := by rw [ht]
          _ = σ * i t := by group
      have e2 : μ j (i t) = μ j (i s) := by
        have e3 : i s = σ * i t * σ⁻¹ := by rw [← e1]; group
        rw [e3, map_mul, map_mul, map_inv, mul_comm (μ j σ), mul_assoc, mul_inv_cancel, mul_one]
      rw [← Module.End.mul_apply, ← map_mul, e1, map_mul, Module.End.mul_apply, hz t, map_smul, e2]
    set c := b.repr (ρ σ (yv j)) j with hc
    have hcy : ρ σ (yv j) = c • yv j := hspan j _ (hpres _ (hyvE j))
    have hσP : ρ σ * P j = c • P j := by
      refine LinearMap.ext fun z => ?_
      have hz := hspan j _ (hPzE j z)
      rw [Module.End.mul_apply, LinearMap.smul_apply, hz, map_smul, hcy, smul_comm]
    have htrσ : ∀ h : U.range, LinearMap.trace ℂ W (ρ σ * ((h : (Module.End ℂ W)ˣ) : Module.End ℂ W)) =
        ∑ m, (μ m σ : ℂ) * (μ m (i (pre h)) : ℂ) := by
      intro h
      rw [hpreval, ← map_mul, htr]
      simp [Units.val_mul]
    have htr1 : LinearMap.trace ℂ W (ρ σ * P j) = c * (Fintype.card U.range : ℂ) := by
      rw [hσP, map_smul, htrP, smul_eq_mul]
    have htr2 : LinearMap.trace ℂ W (ρ σ * P j) = (μ j σ : ℂ) * (Fintype.card U.range : ℂ) := by
      simp only [P, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, htrσ, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ m, ∑ h : U.range, (((ψ j)⁻¹ h : ℂˣ) : ℂ) * ((μ m σ : ℂ) * (μ m (i (pre h)) : ℂ)) =
          (μ m σ : ℂ) * (if m = j then (Fintype.card U.range : ℂ) else 0) := by
        intro m
        rw [← horth j m, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [MonoidHom.mul_apply, Units.val_mul, ← hψ]
        ring
      simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hceq : c = μ j σ := mul_right_cancel₀ hcard0 (htr1.symm.trans htr2)
    rw [hspan j y hy, map_smul, hcy, hceq, smul_comm]
end UpperTheory
