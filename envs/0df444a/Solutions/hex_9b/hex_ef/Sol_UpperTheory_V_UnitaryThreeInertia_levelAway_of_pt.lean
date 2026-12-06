-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.levelAway_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:09.784463+00:00
-- url     : https://prove2.me/submissions/ec8ac09f-6526-4bda-be6e-8b62380cc5b2

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_7f.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostOk
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_77.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LevelAway
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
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
import Theorems.hex_61.hex_15.Thm_P2M_UpperTheory_V_abelian__dvr_finite_d78b2db94687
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
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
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
import Theorems.hex_3a.hex_64.Thm_UpperTheory_V_Base_galEmb_apply
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_24.hex_cb.Thm_UpperTheory_V_UnitaryThreeInertia_hostFrame_ok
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia
private theorem la_avg {A H C : Type} [CommRing A] [IsLocalRing A] [Group H] [Group C] [Finite C] (φ : H →* C)
    (hC : IsUnit (Nat.card C : A)) (a b : H →* GL (Fin 3) A) (ha : ∀ s, φ s = 1 → a s = 1) (hb : ∀ s, φ s = 1 → b s = 1)
    (hab : ∀ s, EntIn (maximalIdeal A) ((a s : Matrix (Fin 3) (Fin 3) A) - (b s : Matrix (Fin 3) (Fin 3) A))) :
    ∃ M : GL (Fin 3) A, ∀ s, a s = M * b s * M⁻¹ := by
  classical
  haveI : Finite (H ⧸ φ.ker) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv
  letI := Fintype.ofFinite (H ⧸ φ.ker)
  have hQ : IsUnit (Fintype.card (H ⧸ φ.ker) : A) := by
    have h1 : Fintype.card (H ⧸ φ.ker) ∣ Nat.card C := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    exact isUnit_of_dvd_unit (Nat.cast_dvd_cast h1) hC
  let a' := QuotientGroup.lift φ.ker a ha
  let b' := QuotientGroup.lift φ.ker b hb
  let M : Matrix (Fin 3) (Fin 3) A := ∑ q, ((a' q * (b' q)⁻¹ : GL (Fin 3) A) : Matrix (Fin 3) (Fin 3) A)
  have hred : ∀ q, (residue A).mapMatrix ((a' q * (b' q)⁻¹ : GL (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) = 1 := by
    intro q
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    have h1 : (residue A).mapMatrix (a s : Matrix (Fin 3) (Fin 3) A) =
        (residue A).mapMatrix (b s : Matrix (Fin 3) (Fin 3) A) := by
      ext i j
      exact Ideal.Quotient.eq.2 (hab s i j)
    show (residue A).mapMatrix ((a s * (b s)⁻¹ : GL (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) = 1
    rw [Units.val_mul, map_mul, h1, ← map_mul, Units.mul_inv, map_one]
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, ← isUnit_iff_ne_zero,
      ← Matrix.isUnit_iff_isUnit_det, map_sum]
    simp only [hred, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have := (hQ.map (residue A)).map (algebraMap _ (Matrix (Fin 3) (Fin 3) (ResidueField A)))
    simpa using this
  refine ⟨hM.unit, fun s => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  show (a' s : Matrix (Fin 3) (Fin 3) A) * M = M * b' s
  rw [Finset.mul_sum, Finset.sum_mul, eq_comm, ← Equiv.sum_comp (Equiv.mulLeft (s : H ⧸ φ.ker))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  simp only [Equiv.coe_mulLeft, map_mul]
  group
private theorem la_left {R : Type} [CommRing R] (k : GG 3 R) (t : Rˣ) :
    (k * GG.ofGL (tor R t) * k⁻¹).left = k.left * tor R t * k.left⁻¹ := by
  have h : k * GG.ofGL (tor R t) = GG.ofGL (k.left * tor R t * k.left⁻¹) * k := by
    refine SemidirectProduct.ext ?_ (by simp)
    rcases Int.units_eq_one_or k.right with h | h <;> simp [h, theta_tor]
  rw [h, mul_inv_cancel_right]
  rfl
private theorem la_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : Rˣ) :
    GG.map f (GG.ofGL (tor R t)) = GG.ofGL (tor S (Units.map f.toMonoidHom t)) := by
  refine SemidirectProduct.ext (Units.ext ?_) rfl
  show (tor R t : Matrix (Fin 3) (Fin 3) R).map f = (tor S _ : Matrix (Fin 3) (Fin 3) S)
  rw [tor_val, tor_val, Matrix.diagonal_map (map_zero f)]
  simp only [← map_zpow]
  rfl
private theorem la_D {O R D : Type} [CommRing O] [IsLocalRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [Group D]
    (η : D →* ℤˣ) (Ψ : D →* Oˣ) (I : Subgroup D) (r : D →* GG 3 R) (hr : HasMult η r) (h : CondD η Ψ I r) :
    ∃ k : GG 3 R, ∀ s ∈ I, η s = 1 →
      r s = k * GG.ofGL (tor R (Units.map (algebraMap O R).toMonoidHom (Ψ s))) * k⁻¹ := by
  obtain ⟨k, -, hk⟩ := h
  refine ⟨GG.ofGL k, fun s hs hη => ?_⟩
  have h1 : conjBy k⁻¹ r s = GG.ofGL (tor R (Units.map (algebraMap O R).toMonoidHom (Ψ s))) := by
    refine SemidirectProduct.ext (Units.ext ?_) (by simp [conjBy, hr s, hη])
    show (conjBy k⁻¹ r s).mat = (tor R _ : Matrix (Fin 3) (Fin 3) R)
    rw [tor_val]
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [hk.ine s hs hη, Matrix.diagonal_apply_eq, ← map_zpow]
      rfl
    · rw [Matrix.diagonal_apply_ne _ hab]
      rcases lt_or_gt_of_ne hab with h | h
      · exact hk.low s hη a b (by have : (a : ℕ) < b := h; simp only [wt, wt1]; omega)
      · exact hk.tri s hη a b (by have : (b : ℕ) < a := h; simp only [wt, wt1]; omega)
  rw [← h1]
  simp [conjBy, mul_assoc]
private theorem la_U {O R D : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [CommRing R] [IsLocalRing R]
    [Algebra O R] [Group D] (η : D →* ℤˣ) (Ψ : D →* Oˣ) (I : Subgroup D) (r : D →* GG 3 R) (hr : Red η Ψ r)
    (h : CondU η Ψ I r) (ht : ∀ s ∈ kerBar η Ψ I, Ψ s = 1) :
    ∃ k : GG 3 R, ∀ s ∈ I, η s = 1 →
      r s = k * GG.ofGL (tor R (Units.map (algebraMap O R).toMonoidHom (Ψ s))) * k⁻¹ := by
  have hu : IsUnit (Nat.card (ResidueField O)ˣ : O) := by
    letI := Fintype.ofFinite (ResidueField O)
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Nat.card_units, Nat.card_eq_fintype_card,
      Nat.cast_pred Fintype.card_pos, FiniteField.cast_card_eq_zero]
    simp
  have hu' : IsUnit (Nat.card (ResidueField O)ˣ : R) := by simpa using hu.map (algebraMap O R)
  let H : Subgroup D := I ⊓ η.ker
  obtain ⟨M, hM⟩ := la_avg (((Units.map (residue O).toMonoidHom).comp Ψ).comp H.subtype) hu'
    ((glPart η r hr.mult).comp (Subgroup.inclusion inf_le_right))
    ((tor R).comp ((Units.map (algebraMap O R).toMonoidHom).comp (Ψ.comp H.subtype)))
    (fun s hs => congrArg SemidirectProduct.left (h s ⟨s.2, hs⟩))
    (fun s hs => by simp [ht s ⟨s.2, hs⟩])
    (fun s => by
      have h1 := congrArg GG.mat (la_map (algebraMap O R) (Ψ s))
      have h2 := hr.red s
      rw [show (r0 η Ψ s).mat.map (algebraMap O R) = _ from h1] at h2
      exact h2)
  refine ⟨GG.ofGL M, fun s hs hη => ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  exact SemidirectProduct.ext (hM ⟨s, hs, hη⟩) ((hr.mult s).trans hη)
open IsDedekindDomain UpperTheory.V in
open scoped Pointwise in
private theorem la_conj {k Ω : Type} [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    {A B : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 k)} (hA : IsPlaceOver A v) (hB : IsPlaceOver B v) :
    ∃ g : G k Ω, ∀ τ ∈ Ine (F := k) B, g⁻¹ * τ * g ∈ Ine (F := k) A := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (F := k) hA hB
  have h : IsLift (RingEquiv.refl k) g.toRingEquiv := fun x => g.commutes x
  have hm : ∀ x, g.toRingEquiv x ∈ B ↔ x ∈ A := fun x => by
    show g • x ∈ B ↔ _
    rw [← hg]
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  exact ⟨g, fun τ hτ => conjGal_mem_Ine h hm hτ⟩
open UpperTheory.V in
private theorem la_cls {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N] (s : G ℚ Ω)
    (h : ∀ ζ : Ω, ζ ^ N = 1 → s ζ = ζ) : Chr.cls ℚ Ω N s = 1 :=
  (Chr.clsFacts ℚ Ω N).2.2.1 s 1 fun ζ hζ => by
    rw [Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hζ, pow_one, h ζ hζ]
open UpperTheory.V UpperTheory.V.Base in
private theorem la_eta {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K]
    [Algebra K Ω] [IsScalarTower ℚ K Ω] (hK : IsQi K) (s : G K Ω) : eta4 Ω (galEmb ℚ K Ω s) = 1 := by
  obtain ⟨-, i, hi⟩ := hK
  have hj : algebraMap K Ω i * algebraMap K Ω i = -1 := by rw [← map_mul, hi, map_neg, map_one]
  have hs : s (algebraMap K Ω i) = algebraMap K Ω i := s.commutes i
  generalize algebraMap K Ω i = j at hj hs
  have h : Chr.cls ℚ Ω 4 (galEmb ℚ K Ω s) = 1 := la_cls 4 _ fun ζ hζ => by
    have h0 : (ζ - 1) * (ζ + 1) * (ζ - j) * (ζ + j) = 0 := by linear_combination hζ - (ζ ^ 2 - 1) * hj
    rw [galEmb_apply]
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h0
    rcases h0 with ((rfl | rfl) | rfl) | rfl <;> simp [hs]
  simp [eta4, Chr.dirG, h]
private theorem la_loc {O G Γ ι K : Type} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [Group G] [Group Γ]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Γ] (F : Frame O G Γ ι) (hF : F.Ok) [Field K]
    [Algebra O K] (g₁ : Γ) (r : Γ →* GG 3 K) (hr : F.IsCharZeroPt g₁ r) (v : ι) (hv : v ≠ F.vl) :
    ∃ k : GG 3 K, ∀ s ∈ F.Iv v, F.ηv v s = 1 →
      r (F.loc v s) = k * GG.ofGL (tor K (Units.map (algebraMap O K).toMonoidHom (F.Ψv v s))) * k⁻¹ := by
  obtain ⟨A, _, _, t, r', hp, he⟩ := hr
  have hred : Red (F.ηv v) (F.Ψv v) (r'.comp (F.loc v)) := ⟨fun g => hp.mult _, fun g => hp.red _⟩
  obtain ⟨k, hk⟩ : ∃ k : GG 3 A, ∀ s ∈ F.Iv v, F.ηv v s = 1 → (r'.comp (F.loc v)) s =
      k * GG.ofGL (tor A (Units.map (algebraMap O A).toMonoidHom (F.Ψv v s))) * k⁻¹ := by
    by_cases hb : v ∈ F.Sb
    · exact la_D _ _ _ _ hred.mult ((hp.loc v).2.1 hb)
    · have hT : v ∉ F.Tb := fun h => h.elim hv hb
      exact la_U _ _ _ _ hred ((hp.loc v).2.2 hT) (hF.teich v hT)
  refine ⟨(GG.ofGL (tor K t))⁻¹ * GG.map (A.val : A →+* K) k, fun s hs hη => ?_⟩
  have h1 : GG.map (A.val : A →+* K) (r' (F.loc v s)) = GG.ofGL (tor K t) * r (F.loc v s) * (GG.ofGL (tor K t))⁻¹ :=
    DFunLike.congr_fun he _
  have h2 : r' (F.loc v s) = _ := hk s hs hη
  rw [h2, map_mul, map_mul, map_inv, la_map] at h1
  have h3 : Units.map (A.val : A →+* K).toMonoidHom (Units.map (algebraMap O A).toMonoidHom (F.Ψv v s)) =
      Units.map (algebraMap O K).toMonoidHom (F.Ψv v s) := Units.ext (A.val.commutes _)
  rw [h3] at h1
  rw [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_assoc, ← mul_assoc _ _ (GG.ofGL (tor K t)),
    ← mul_assoc _ _ (GG.ofGL (tor K t)), ← mul_assoc (GG.map _ k), h1]
  group
end

set_option autoImplicit false
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia
open UpperTheory.V UpperTheory.V.Base
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] (c : Coef l) {N : ℕ} [NeZero N] (e : ℕ) (ψ : DirichletCharacter c.O N) (o₁ : ℕ), HostData l e ψ o₁ →
    ∀ (S : Finset Pl) (A : S → ValuationSubring Ω) (F : Frame c.O (Formalism.ConjugateSelfDual.G ℚ Ω) (Gam Ω S) S), IsHostFrame Ω c e ψ S A F →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsScalarTower ℚ K Ω], IsQi K → ∀ (g₁ : Gam Ω S), F.Marked g₁ → ∀ r : Gam Ω S →* GG 3 (PadicAlgCl l), F.IsCharZeroPt g₁ r → ∀ ρ : G K Ω →* GL (Fin 3) (Qbar l), (∀ s : G K Ω, (ρ s : Matrix (Fin 3) (Fin 3) (Qbar l)) = (r (toGS Ω _ (s.restrictScalars ℚ))).mat) → Af.LevelAway l N ρ := by
  intro Ω _ _ _ l _ c N _ e ψ o₁ hD S A F hF K _ _ _ _ hK g₁ _ r hr ρ hρ w hw
  have hok := hostFrame_ok Ω c e ψ o₁ hD S A F hF
  haveI : IsAlgClosure K Ω := ⟨IsAlgClosure.isAlgClosed ℚ,
    haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
    Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  haveI : Finite (ResidueField c.O) := (abelian₂.dvr_finite l c.O).2.1
  obtain ⟨B, hB⟩ := exists_isPlaceOver Ω w
  refine ⟨B, hB, ?_⟩
  have hρ' : ∀ s, ρ s = (r (toGS Ω _ (galEmb ℚ K Ω s))).left := fun s => Units.ext (hρ s)
  have hI : ∀ s ∈ Ine (F := K) B, galEmb ℚ K Ω s ∈ Ine (F := ℚ) B := fun s hs => hs
  have hl : ¬ B.valuation (l : Ω) < 1 := fun h => hw (((places K Ω l B).2.2.1 w hB).1 h)
  obtain ⟨p1, p2, p3, p4⟩ := places ℚ Ω l B
  have htriv : (∀ s ∈ Ine (F := ℚ) B, toGS Ω (S : Set Pl) s = 1) →
      ∃ χ : Fin 3 → G K Ω →* (Qbar l)ˣ, (∀ i, Af.KillsMu N (χ i)) ∧ Af.IsDiagOn ρ (Ine (F := K) B) χ := fun h =>
    ⟨fun _ => 1, fun _ _ _ => rfl, 1, fun s hs => by rw [hρ', h _ (hI s hs), map_one]; simp⟩
  by_cases hT : B = ⊤
  · exact htriv fun s hs => by rw [(p2 hT).1, Subgroup.mem_bot] at hs; rw [hs, map_one]
  obtain ⟨v, hv⟩ := p1 hT
  by_cases hvS : v ∈ S
  swap
  · refine htriv fun s hs => (QuotientGroup.eq_one_iff s).2 ?_
    refine Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ?_)
    simp only [Set.mem_iUnion]
    exact ⟨v, hvS, B, hv, hs⟩
  have hvl : (⟨v, hvS⟩ : S) ≠ F.vl := fun h => hl ((p3 v hv).2 (by have := hF.vl; rw [← h] at this; exact this))
  obtain ⟨k, hk⟩ := la_loc F hok g₁ r hr ⟨v, hvS⟩ hvl
  obtain ⟨g, hg⟩ := la_conj (hF.isOver ⟨v, hvS⟩) hv
  let θ : G K Ω →* (Qbar l)ˣ := (Units.map (algebraMap c.O (PadicAlgCl l)).toMonoidHom).comp
    ((Chr.dirG ℚ Ω ψ).comp (galEmb ℚ K Ω))
  refine ⟨fun i => θ ^ wt1 i, fun i s hs => ?_, ((r (toGS Ω _ g) * k).left)⁻¹, fun s hs => ?_⟩
  · have : Chr.cls ℚ Ω N (galEmb ℚ K Ω s) = 1 := la_cls N _ hs
    simp [θ, Chr.dirG, this]
  have h2 := hg _ (hI s hs)
  have h3 : g⁻¹ * galEmb ℚ K Ω s * g ∈ F.D ⟨v, hvS⟩ := by rw [hF.D]; exact h2.1
  have h4 : F.ηv ⟨v, hvS⟩ ⟨_, h3⟩ = 1 := by
    show F.η.comp F.π (g⁻¹ * galEmb ℚ K Ω s * g) = 1
    rw [hF.η, map_mul, map_mul, la_eta hK, map_inv, mul_one, inv_mul_cancel]
  have h5 : F.Ψv ⟨v, hvS⟩ ⟨_, h3⟩ = Chr.dirG ℚ Ω ψ (galEmb ℚ K Ω s) := by
    show F.Ψ.comp F.π (g⁻¹ * galEmb ℚ K Ω s * g) = _
    have : cycZ ℚ Ω l (galEmb ℚ K Ω s) = 1 := p4 hl (hI s hs)
    rw [hF.Ψ, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
    simp [Chr.Psi, chiO, this]
  have h6 := hk ⟨_, h3⟩ (by rw [Subgroup.mem_subgroupOf, hF.I]; exact h2) h4
  have h7 : F.loc ⟨v, hvS⟩ ⟨_, h3⟩ = (toGS Ω _ g)⁻¹ * toGS Ω _ (galEmb ℚ K Ω s) * toGS Ω _ g := by
    show F.π (g⁻¹ * galEmb ℚ K Ω s * g) = _
    rw [hF.π, map_mul, map_mul, map_inv]
  rw [h5, h7, map_mul, map_mul, map_inv] at h6
  have h8 : r (toGS Ω _ (galEmb ℚ K Ω s)) =
      r (toGS Ω _ g) * k * GG.ofGL (tor _ (θ s)) * (r (toGS Ω _ g) * k)⁻¹ := by
    rw [_root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc _ k⁻¹, ← mul_assoc k, ← mul_assoc k]
    erw [← h6]
    group
  rw [hρ', h8, la_left, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right, tor_val]
  rfl
end UpperTheory.V.UnitaryThreeInertia
