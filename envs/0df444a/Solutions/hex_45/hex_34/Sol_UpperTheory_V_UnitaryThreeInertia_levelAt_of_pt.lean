-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.levelAt_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:39:43.852701+00:00
-- url     : https://prove2.me/submissions/1e8dd00b-e3ee-4a96-9e09-44a381f94d1a

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_ef.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DyadicCharacterPowerNeOne
import Definitions.hex_8d.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_GaussianFieldRangeEqKerQuarticChar
import Definitions.hex_ee.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbFam
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_5b.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalMultiplication
import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LevelAt
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_4a.hex_2f.Thm_GlobalTheory_CycInertia_cycZ_Ine_surjective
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
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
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
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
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
import Theorems.hex_d6.hex_31.Thm_ReciprocityTheory_Gal_isPlaceOver_placeOf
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
import Theorems.hex_29.hex_3b.Thm_UpperTheory_Reformulated_B_UpperTriangularThreeDiagonalOfMul_diag_mul
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_bd.hex_bf.Thm_UpperTheory_V_Chr_placesQ
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_91.hex_11.Thm_UpperTheory_V_UnitaryThreeInertia_exists_sigma
import Theorems.hex_95.hex_e1.Thm_UpperTheory_V_UnitaryThreeInertia_gaussian_field_range_eq_ker_quartic_char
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
private theorem conj_left {R : Type} [CommRing R] (x y : GG 3 R) (hy : y.right = 1) :
    (x * y * x⁻¹).left = x.left * sgnAct 3 R x.right y.left * x.left⁻¹ := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left, hy, mul_one]
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
private theorem conjBy_left {D R : Type} [Group D] [CommRing R] (h : GL (Fin 3) R) (r : D →* GG 3 R) (d : D)
    (hd : (r d).right = 1) : (conjBy h r d).left = h * (r d).left * h⁻¹ := by
  have := conj_left (GG.ofGL h) (r d) hd
  rw [SemidirectProduct.left_inl, SemidirectProduct.right_inl, sgnAct_one] at this
  exact this
private theorem conjBy_right {D R : Type} [Group D] [CommRing R] (h : GL (Fin 3) R) (r : D →* GG 3 R) (d : D) :
    (conjBy h r d).right = (r d).right := by
  show (GG.ofGL h * r d * (GG.ofGL h)⁻¹).right = _
  simp
private theorem diag_mul {R : Type} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) (hX : ∀ i j, j < i → X i j = 0)
    (hY : ∀ i j, j < i → Y i j = 0) (a : Fin 3) : (X * Y) a a = X a a * Y a a :=
  _root_.UpperTheory.Reformulated.B.UpperTriangularThreeDiagonalOfMul.diag_mul X Y hX hY a
private theorem tri_sgn {R : Type} [CommRing R] (ε : ℤˣ) (T : GL (Fin 3) R) (hT : ∀ i j, j < i → T i j = 0) :
    (∀ i j, j < i → sgnAct 3 R ε T i j = 0) ∧ ∀ (u : Rˣ) (I : Ideal R), (∀ a, T a a - ((u ^ wt1 a : Rˣ) : R) ∈ I) →
      ∀ a, sgnAct 3 R ε T a a - ((u ^ wt1 a : Rˣ) : R) ∈ I := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [sgnAct_one]
    exact ⟨hT, fun _ _ h => h⟩
  rw [sgnAct_neg_one]
  have h1 : ∀ a b, theta T a b = (T⁻¹ : GL (Fin 3) R) b.rev a.rev := by
    intro a b
    rw [theta_val]
    generalize ((T⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = X
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Jmat, Fin.rev]
  have h2 : ∀ i j, j < i → (T⁻¹ : GL (Fin 3) R) i j = 0 := by
    have := T.invertible
    have h3 : (T : Matrix (Fin 3) (Fin 3) R).BlockTriangular id := fun i j h => hT i j h
    have h4 := Matrix.blockTriangular_inv_of_blockTriangular h3
    intro i j h
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact h4 h
  refine ⟨fun i j h => by rw [h1, h2 _ _ (Fin.rev_lt_rev.2 h)], fun u I h a => ?_⟩
  have h5 := diag_mul _ _ hT h2 a.rev
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at h5
  have h6 : ((u ^ wt1 a : Rˣ) : R) * ((u ^ wt1 a.rev : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← _root_.zpow_add, show wt1 a + wt1 a.rev = 0 by fin_cases a <;> rfl, zpow_zero, Units.val_one]
  rw [h1]
  have h7 := I.mul_mem_left (-((T⁻¹ : GL (Fin 3) R) a.rev a.rev * ((u ^ wt1 a : Rˣ) : R))) (h a.rev)
  convert h7 using 1
  linear_combination (-((u ^ wt1 a : Rˣ) : R)) * h5 - (T⁻¹ : GL (Fin 3) R) a.rev a.rev * h6
private theorem unit_sep {R : Type} [CommRing R] [IsLocalRing R] (u : Rˣ) (hu : IsUnit ((u : R) ^ 2 - 1)) {i j : Fin 3}
    (hij : i ≠ j) : ((u ^ wt1 i : Rˣ) : R) - ((u ^ wt1 j : Rˣ) : R) ∉ maximalIdeal R := by
  intro h
  have h1 := (Ideal.Quotient.eq (I := maximalIdeal R)).2 h
  have h2 : Units.map (residue R).toMonoidHom u ^ wt1 i = Units.map (residue R).toMonoidHom u ^ wt1 j := by
    rw [← map_zpow, ← map_zpow]
    exact Units.ext h1
  have h3 : Units.map (residue R).toMonoidHom u ^ 2 = 1 := by
    generalize Units.map (residue R).toMonoidHom u = v at h2
    have h4 : v ^ (wt1 i - wt1 j) = 1 := by rw [_root_.zpow_sub, h2, mul_inv_cancel]
    have h5 : wt1 i - wt1 j ∣ 2 := by
      revert hij; fin_cases i <;> fin_cases j <;> simp [wt1] <;> decide
    obtain ⟨k, hk⟩ := h5
    rw [← zpow_natCast, Nat.cast_ofNat, hk, _root_.zpow_mul, h4, _root_.one_zpow]
  have h6 : residue R ((u : R) ^ 2 - 1) = 0 := by
    rw [map_sub, map_pow, map_one, sub_eq_zero]
    exact congrArg Units.val h3
  exact (residue_eq_zero_iff _).1 h6 hu
private theorem key {O K G Γ ι A : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] [Group G] [Group Γ]
    [TopologicalSpace Γ] (F : Frame O G Γ ι) (g₁ : Γ) (r : Γ →* GG 3 K) [CommRing A] [IsLocalRing A] [Algebra O A]
    [IsLocalHom (algebraMap O A)] (val : A →ₐ[O] K) (hval : Function.Injective val) (t : Kˣ) (r' : Γ →* GG 3 A)
    (hpt : F.IsPt g₁ r') (hpush : push val r' = conjBy (tor K t) r) (γ : Γ) :
    ∃ P : GL (Fin 3) K, ∀ d : F.D F.vl, F.ηv _ d = 1 → ∀ X, X = P * (r (γ * F.loc _ d * γ⁻¹)).left * P⁻¹ →
      (∀ i j, j < i → X i j = 0) ∧ (d ∈ F.Iv _ → ∀ a, X a a = algebraMap O K (psi (F.Ψv _) a d)) ∧
      (IsUnit ((F.Ψv _ d : O) ^ 2 - 1) → ∀ u : O, u - 1 ∈ maximalIdeal O → ∀ i j, i ≠ j →
        X i i ≠ X j j * algebraMap O K u) := by
  obtain ⟨h, hh, htri⟩ := (hpt.loc F.vl).1 rfl
  let f : GL (Fin 3) A →* GL (Fin 3) K := GeneralLinearGroup.map (val : A →+* K)
  let ε := (r' γ).right
  refine ⟨f (sgnAct 3 A ε h⁻¹ * (r' γ).left⁻¹) * tor K t, fun d hd X hX => ?_⟩
  have hd' : (r' (F.loc _ d)).right = 1 := (hpt.mult _).trans hd
  let T := (conjBy h⁻¹ (r'.comp (F.loc _)) d).left
  have hT : T = h⁻¹ * (r' (F.loc _ d)).left * h := by
    have := conjBy_left h⁻¹ (r'.comp (F.loc _)) d hd'
    rwa [inv_inv] at this
  have e1 : ∀ s, (r' s).right = 1 → f (r' s).left = tor K t * (r s).left * (tor K t)⁻¹ := fun s hs => by
    have h1 := DFunLike.congr_fun hpush s
    have h2 : (r s).right = 1 := by
      rw [← conjBy_right (tor K t), ← h1]; exact hs
    rw [← conjBy_left _ _ _ h2, ← h1]
    rfl
  have e2 : X = f (sgnAct 3 A ε T) := by
    have h1 := e1 (γ * F.loc _ d * γ⁻¹) (by simp [hd'])
    rw [map_mul, map_mul, map_inv, conj_left _ _ hd'] at h1
    have h2 : (r (γ * F.loc _ d * γ⁻¹)).left = (tor K t)⁻¹ * f ((r' γ).left * sgnAct 3 A ε (r' (F.loc _ d)).left *
      (r' γ).left⁻¹) * tor K t := by
      rw [h1]; group
    rw [hX, h2, hT]
    simp only [map_mul, map_inv]
    group
  have e3 : ∀ i j, X i j = val (sgnAct 3 A ε T i j) := fun i j => by rw [e2]; rfl
  have up : ∀ i j, j < i → T i j = 0 := fun i j hij => htri.tri d hd i j (by
    have : (j : ℕ) < i := hij
    simp only [wt, wt1]; omega)
  obtain ⟨s1, s2⟩ := tri_sgn ε T up
  let u₀ : Aˣ := Units.map (algebraMap O A).toMonoidHom (F.Ψv _ d)
  have hu : ∀ a, ((u₀ ^ wt1 a : Aˣ) : A) = algebraMap O A (psi (F.Ψv _) a d) := fun a => by
    rw [← map_zpow]; rfl
  refine ⟨fun i j hij => by rw [e3, s1 i j hij, map_zero], fun hI a => ?_, fun hun u hu1 i j hij he => ?_⟩
  · have := s2 u₀ ⊥ (fun a => by rw [Ideal.mem_bot, sub_eq_zero, hu]; exact htri.ine d hI hd a) a
    rw [Ideal.mem_bot, sub_eq_zero, hu] at this
    rw [e3, this, AlgHom.commutes]
  · have hres : ∀ a, T a a - ((u₀ ^ wt1 a : Aˣ) : A) ∈ maximalIdeal A := fun a => by
      have h1 : GeneralLinearGroup.map (residue A) h = 1 := by
        ext a b
        have := (residue_eq_zero_iff _).2 (hh a b)
        rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
        refine this.trans ?_
        simp [Matrix.one_apply, apply_ite (residue A)]
      have h2 : GeneralLinearGroup.map (residue A) T = GeneralLinearGroup.map (residue A) (r' (F.loc _ d)).left := by
        rw [hT, map_mul, map_mul, map_inv, h1, inv_one, one_mul, mul_one]
      have h3 : residue A (T a a) = residue A ((r' (F.loc _ d)).mat a a) :=
        congrArg (fun Y : GL (Fin 3) (ResidueField A) => Y a a) h2
      have h4 := hpt.red (F.loc _ d) a a
      have h5 : ((r0 F.η F.Ψ (F.loc _ d)).mat.map (algebraMap O A)) a a = ((u₀ ^ wt1 a : Aˣ) : A) := by
        rw [hu, Matrix.map_apply, GG.mat, unitaryThreeReflection_left, tor_val, Matrix.diagonal_apply_eq]
        rfl
      rw [Matrix.sub_apply, h5, ← residue_eq_zero_iff, map_sub] at h4
      rw [← residue_eq_zero_iff, map_sub, h3, h4]
    have h6 := s2 u₀ _ hres
    have h7 : algebraMap O A u - 1 ∈ maximalIdeal A := by
      rw [← map_one (algebraMap O A), ← map_sub]
      exact map_nonunit _ _ hu1
    have h8 : sgnAct 3 A ε T i i = sgnAct 3 A ε T j j * algebraMap O A u := by
      rw [e3, e3] at he
      exact hval (by rw [he, map_mul, AlgHom.commutes])
    refine unit_sep u₀ (by simpa [u₀] using hun.map (algebraMap O A)) hij ?_
    have h9 := sub_mem (add_mem (h6 j) ((maximalIdeal A).mul_mem_left (sgnAct 3 A ε T j j) h7)) (h6 i)
    convert h9 using 1
    rw [h8]; ring
private theorem loc_hom {O K : Type} [CommRing O] [Field K] [Algebra O K] (hinj : Function.Injective (algebraMap O K))
    (A : Subalgebra O K) [Module.Finite O A] : IsLocalHom (algebraMap O A) := by
  have : FaithfulSMul O A := (faithfulSMul_iff_algebraMap_injective O A).2 fun x y hxy =>
    hinj (congrArg A.val hxy)
  exact Algebra.IsIntegral.isLocalHom O A
private theorem chr_conj {G C : Type} [Group G] [CommGroup C] (χ : G →* C) (u x : G) : χ (u⁻¹ * x * u) = χ x := by
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
private theorem exists_diag {H k : Type} [Group H] [Field k] (X : H →* GL (Fin 3) k)
    (hX : ∀ s i j, j < i → X s i j = 0) : ∃ κ : Fin 3 → H →* kˣ, ∀ i s, X s i i = κ i s :=
  ⟨fun i => MonoidHom.toHomUnits
    { toFun := fun s => X s i i
      map_one' := by simp
      map_mul' := fun s t => by rw [map_mul, Units.val_mul, diag_mul _ _ (hX s) (hX t)] }, fun _ _ => rfl⟩
end

set_option autoImplicit false
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia
open UpperTheory.V.Base
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] (c : Coef l) {N : ℕ} [NeZero N] (e : ℕ) (ψ : DirichletCharacter c.O N) (o₁ : ℕ), HostData l e ψ o₁ →
    ∀ (S : Finset Pl) (A : S → ValuationSubring Ω) (F : Frame c.O (Formalism.ConjugateSelfDual.G ℚ Ω) (Gam Ω S) S), IsHostFrame Ω c e ψ S A F →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsScalarTower ℚ K Ω], IsQi K → ∀ (g₁ : Gam Ω S), F.Marked g₁ → ∀ r : Gam Ω S →* GG 3 (PadicAlgCl l), F.IsCharZeroPt g₁ r → ∀ ρ : G K Ω →* GL (Fin 3) (Qbar l), (∀ s : G K Ω, (ρ s : Matrix (Fin 3) (Fin 3) (Qbar l)) = (r (toGS Ω _ (s.restrictScalars ℚ))).mat) → Af.LevelAt l N ![(e : ℤ), 0, -(e : ℤ)] ρ := by
  intro Ω _ _ _ l hl c N _ e ψ o₁ hD S A F hF K _ _ _ _ hK g₁ _ r hr ρ hρ w hw
  obtain ⟨A', _, _, t, r', hpt, hpush⟩ := hr
  have := loc_hom (O := c.O) Subtype.val_injective A'
  let B := placeOf Ω w
  have hB : IsPlaceOver B w := isPlaceOver_placeOf Ω w
  have hBl : B.valuation (l : Ω) < 1 := by
    have h := hB ((l : ℕ) : 𝓞 K)
    have e : algebraMap K Ω (((l : ℕ) : 𝓞 K) : K) = (l : Ω) := by simp
    rw [e] at h
    exact h.2 hw
  have hAl : (A F.vl).valuation (l : Ω) < 1 := by
    have h := hF.isOver F.vl ((l : ℕ) : 𝓞 ℚ)
    have e : algebraMap ℚ Ω (((l : ℕ) : 𝓞 ℚ) : ℚ) = (l : Ω) := by simp
    rw [e] at h
    exact h.2 hF.vl
  obtain ⟨u, hu, huI⟩ := (Chr.placesQ Ω).2.2 l B _ hl.out hBl hAl
  obtain ⟨u', hu', -⟩ := (Chr.placesQ Ω).2.2 l _ B hl.out hAl hBl
  have hrg := (gaussian_field_range_eq_ker_quartic_char.2 Ω K hK).1
  have hη : ∀ d : F.D F.vl, F.ηv _ d = eta4 Ω d := fun d => DFunLike.congr_fun hF.η d.1
  have hΨ : ∀ d : F.D F.vl, F.Ψv _ d = Chr.Psi l e (Chr.dirG ℚ Ω ψ) d := fun d => DFunLike.congr_fun hF.Ψ d.1
  have hDec : ∀ s : G K Ω, s ∈ Dec (F := K) B ↔ galEmb ℚ K Ω s ∈ Dec (F := ℚ) B := fun s => by
    rw [mem_Dec, mem_Dec]
    exact Iff.rfl
  have hIne : ∀ s : G K Ω, s ∈ Ine (F := K) B ↔ galEmb ℚ K Ω s ∈ Ine (F := ℚ) B := fun s =>
    and_congr (hDec s) Iff.rfl
  obtain ⟨P, hP⟩ := key F g₁ r A'.val Subtype.val_injective t r' hpt hpush (F.π u)
  let d : Dec (F := K) B → F.D F.vl := fun s => ⟨u⁻¹ * galEmb ℚ K Ω s * u, hF.D _ ▸ hu _ ((hDec s).1 s.2)⟩
  have hd : ∀ s, F.ηv _ (d s) = 1 := fun s => by
    rw [hη, chr_conj, ← MonoidHom.mem_ker, ← hrg]
    exact ⟨_, rfl⟩
  have hP' := fun s : Dec (F := K) B => hP (d s) (hd s) (P * ρ s * P⁻¹) (by
    have h1 : F.π u * F.loc _ (d s) * (F.π u)⁻¹ = toGS Ω _ (galEmb ℚ K Ω s) := by
      show F.π u * F.π (u⁻¹ * galEmb ℚ K Ω s * u) * (F.π u)⁻¹ = _
      rw [← hF.π, map_mul, map_mul, map_inv]
      group
    rw [h1, show ρ s = (r (toGS Ω _ (galEmb ℚ K Ω s))).left from Units.ext (hρ s)])
  obtain ⟨κ, hκ⟩ := exists_diag ((MulAut.conj P).toMonoidHom.comp (ρ.comp (Dec (F := K) B).subtype))
    fun s => (hP' s).1
  replace hκ : ∀ i (s : Dec (F := K) B), (P * ρ s * P⁻¹ : GL (Fin 3) (Qbar l)) i i = κ i s := hκ
  let m : c.Oˣ →* (Qbar l)ˣ := Units.map (algebraMap c.O (PadicAlgCl l)).toMonoidHom
  have hcyc : ∀ s : G K Ω, cycBar K Ω l s = m (chiO ℚ Ω l c.O (galEmb ℚ K Ω s)) := fun s => Units.ext rfl
  refine ⟨B, hB, fun i => (m.comp ((Chr.dirG ℚ Ω ψ).comp (galEmb ℚ K Ω))) ^ wt1 i, κ, fun i s hs => ?_,
    ⟨P, fun s => ⟨(hP' s).1, fun i => hκ i s⟩⟩, fun i s hs => ?_, Or.inl fun i j hij => ?_⟩
  · have h1 : Chr.cls ℚ Ω N (galEmb ℚ K Ω s) = 1 := (Chr.clsFacts ℚ Ω N).2.2.1 _ 1 fun x hx => by
      refine (hs x hx).trans ?_
      rw [Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hx, pow_one]
    show m (ψ.toUnitHom (Chr.cls ℚ Ω N (galEmb ℚ K Ω s))) ^ wt1 i = 1
    rw [h1, map_one, map_one, _root_.one_zpow]
  · have h1 := (hP' s).2.1 (by
      rw [Subgroup.mem_subgroupOf, hF.I]
      exact huI _ ((hIne s).1 hs)) i
    have h2 : κ i s = m (F.Ψv _ (d s) ^ wt1 i) := Units.ext ((hκ i s).symm.trans h1)
    rw [h2, hΨ, chr_conj, hcyc, show ![(e : ℤ), 0, -(e : ℤ)] i = e * wt1 i by fin_cases i <;> simp [wt1]]
    show m ((chiO ℚ Ω l c.O _ ^ (e : ℤ) * Chr.dirG ℚ Ω ψ _) ^ wt1 i) = _ * m (Chr.dirG ℚ Ω ψ _) ^ wt1 i
    rw [mul_zpow, map_mul, map_zpow, map_zpow, map_zpow, _root_.zpow_mul]
  · by_cases h : i = j
    · subst h
      have hun : IsUnit (1 + (l : ℤ_[l])) := by
        rw [PadicInt.isUnit_iff]
        exact_mod_cast PadicInt.norm_natCast_eq_one_iff.2 (show l.Coprime (1 + l) by simp)
      obtain ⟨σ, hσ, h1⟩ := GlobalTheory.CycInertia.cycZ_Ine_surjective Ω l B hBl hun.unit
      have h2 : σ ^ 2 ∈ (galEmb ℚ K Ω).range := by
        rw [hrg, MonoidHom.mem_ker, map_pow, Int.units_sq]
      obtain ⟨s, hs⟩ := h2
      have h3 := DFunLike.congr_fun hij ⟨s, (hDec s).2 (hs ▸ pow_mem hσ.1 2)⟩
      rw [MonoidHom.mul_apply, left_eq_mul] at h3
      have h4 : cycZ K Ω l s = 1 := by
        refine Units.ext (Subtype.val_injective ((algebraMap ℚ_[l] (Qbar l)).injective ?_))
        exact (congrArg Units.val h3).trans (map_one _).symm
      have h5 : cycZ ℚ Ω l (galEmb ℚ K Ω s) = 1 := h4
      rw [hs, map_pow, h1] at h5
      have h6 : (1 + (l : ℤ_[l])) ^ 2 = 1 := congrArg Units.val h5
      have h7 : (1 + l) ^ 2 = 1 := by exact_mod_cast h6
      have := hl.out.pos
      nlinarith
    · obtain ⟨x, hx1, hx2, hx3⟩ := exists_sigma Ω c e ψ o₁ hD S A F hF F.vl (Set.mem_insert _ _)
      have h2 : u'⁻¹ * x * u' ∈ (galEmb ℚ K Ω).range := by
        rw [hrg, MonoidHom.mem_ker, chr_conj, ← hη, hx1]
      obtain ⟨s, hs⟩ := h2
      have hs' : s ∈ Dec (F := K) B := (hDec s).2 (hs ▸ hu' _ (hF.D _ ▸ x.2))
      have h3 := congrArg Units.val (DFunLike.congr_fun hij ⟨s, hs'⟩)
      refine (hP' ⟨s, hs'⟩).2.2 ?_ (chiO ℚ Ω l c.O (galEmb ℚ K Ω s) : c.Oˣ) ?_ i j h ?_
      · rwa [hΨ, chr_conj, hs, chr_conj, ← hΨ]
      · rw [hs, chr_conj]
        have : IsLocalHom (algebraMap ℤ_[l] c.O) := (dvrFacts l c.O).2.2.1
        have h4 : PadicInt.toZModPow 1 ((cycZ ℚ Ω l x : ℤ_[l]) - 1) = 0 := by
          have := congrArg Units.val hx3
          rw [map_sub, map_one, sub_eq_zero]
          simpa [cycMod] using this
        have h5 : (cycZ ℚ Ω l x : ℤ_[l]) - 1 ∈ maximalIdeal ℤ_[l] := by
          rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (l : ℤ_[l]), ← PadicInt.ker_toZModPow]
          exact h4
        have h6 := map_nonunit (algebraMap ℤ_[l] c.O) _ h5
        rwa [map_sub, map_one] at h6
      · rw [hκ, hκ, h3, MonoidHom.mul_apply, Units.val_mul]
        rfl
end UpperTheory.V.UnitaryThreeInertia
