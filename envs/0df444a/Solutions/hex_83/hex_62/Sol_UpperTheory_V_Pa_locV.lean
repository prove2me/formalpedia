-- Prove2me | solution 1 for UpperTheory.V.Pa.locV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:41:22.136304+00:00
-- url     : https://prove2.me/submissions/32f651fb-cac0-4af3-b302-1cdb54a54416

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_a1.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_MemW1IffPattern
import Definitions.hex_c4.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_OneCount
import Definitions.hex_2e.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_HomCount
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_FiltCount
import Definitions.hex_80.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EntryZero
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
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
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_44.hex_70.Thm_UpperTheory_V_Pa_filtCount
import Theorems.hex_60.hex_4d.Thm_UpperTheory_V_Pa_homCount
import Theorems.hex_7c.hex_ff.Thm_UpperTheory_V_Pa_oneCount
import Theorems.hex_e0.hex_bd.Thm_UpperTheory_V_Pa_rho1
import Theorems.hex_54.hex_85.Thm_UpperTheory_V_Pa_tri
import Theorems.hex_bc.hex_c0.Thm_UpperTheory_V_Pa_tyCard
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
private theorem filt_ht {Z Y ι : Type} [AddCommGroup Z] [AddCommGroup Y] [Fintype ι] (ht : ι → ℕ) (f : ι → Z →+ Y)
    (P : ι → Set Y) (h0 : ∀ z, (∀ i, f i z = 0) → z = 0) (hP : ∀ i, (P i).Finite)
    (hf : ∀ i z, (∀ j, ht j < ht i → f j z = 0) → f i z ∈ P i) : Finite Z ∧ Nat.card Z ≤ ∏ i, (P i).ncard := by
  classical
  let σ := Fintype.equivFin ι
  let key : ι → Lex (ℕ × Fin (Fintype.card ι)) := fun i => toLex (ht i, σ i)
  have hkey : Function.Injective key := fun a b hab =>
    σ.injective (by simpa [key] using congrArg (fun p => (ofLex p).2) hab)
  letI : LinearOrder ι := LinearOrder.lift' key hkey
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have hmono : ∀ a b : Fin (Fintype.card ι), ht (e a) < ht (e b) → a < b := by
    intro a b hab
    have : e a < e b := by
      show key (e a) < key (e b)
      exact Prod.Lex.lt_iff.mpr (Or.inl hab)
    exact e.lt_iff_lt.mp this
  obtain ⟨hfin, hcard⟩ := filtCount Z Y (Fintype.card ι) (fun a => f (e a)) (fun a => P (e a))
    (fun z hz => h0 z (fun i => by simpa using hz (e.symm i)))
    (fun a => hP _)
    (fun a z hz => hf (e a) z (fun j hj => by
      simpa using hz (e.symm j) (hmono _ _ (by simpa using hj))))
  refine ⟨hfin, hcard.trans_eq ?_⟩
  exact Equiv.prod_comp e.toEquiv (fun i => (P i).ncard)
private theorem conj_entry {R : Type} [CommRing R] {n : ℕ} (T B T' : Matrix (Fin n) (Fin n) R)
    (hT : ∀ i j, j < i → T i j = 0) (hT' : ∀ i j, j < i → T' i j = 0) (i j : Fin n)
    (hB : ∀ p q, i ≤ p → q ≤ j → (p ≠ i ∨ q ≠ j) → B p q = 0) : (T * B * T') i j = T i i * B i j * T' j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro p _ hp
      by_cases hpi : i ≤ p
      · rw [hB p j hpi le_rfl (Or.inl hp)]
        ring
      · rw [hT i p (not_le.mp hpi)]
        ring
    · simp
  · intro q _ hq
    by_cases hqj : q ≤ j
    · rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro p _
      by_cases hpi : i ≤ p
      · rw [hB p q hpi hqj (Or.inr hq)]
        ring
      · rw [hT i p (not_le.mp hpi)]
        ring
    · rw [hT' q j (not_le.mp hqj)]
      ring
  · simp
private theorem co_mul {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g : ℕ} (o : Option (Fin g)) (c c' : A)
    (y : DD X g) : co X o (algebraMap A (DD X g) c * y * algebraMap A (DD X g) c') = (c * c') • co X o y := by
  cases o with
  | none =>
    show algebraMap A X c * y.a * algebraMap A X c' = (c * c') • y.a
    rw [Algebra.smul_def, map_mul]
    ring
  | some j =>
    show (algebraMap A X c * y.a) * 0 + (algebraMap A X c * y.ep j + 0 * y.a) * algebraMap A X c' =
      (c * c') • y.ep j
    rw [Algebra.smul_def, map_mul]
    ring
private theorem adic_mul {D R : Type} [TopologicalSpace D] [CommRing R] {I : Ideal R} {f f' : D → R}
    (h : AdicCont I f) (h' : AdicCont I f') : AdicCont I fun g => f g * f' g := by
  intro N
  have e : (fun g => Ideal.Quotient.mk (I ^ N) (f g * f' g)) =
      fun g => Ideal.Quotient.mk (I ^ N) (f g) * Ideal.Quotient.mk (I ^ N) (f' g) :=
    funext fun g => map_mul _ _ _
  show IsLocallyConstant (fun g => Ideal.Quotient.mk (I ^ N) (f g * f' g))
  rw [e]
  exact (h N).comp₂ (h' N) _
private theorem adic_sum {D R ι : Type} [TopologicalSpace D] [CommRing R] {I : Ideal R} (s : Finset ι) {f : ι → D → R}
    (h : ∀ i, AdicCont I (f i)) : AdicCont I fun g => ∑ i ∈ s, f i g := by
  classical
  intro N
  show IsLocallyConstant (fun g => Ideal.Quotient.mk (I ^ N) (∑ i ∈ s, f i g))
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, map_zero]
    exact IsLocallyConstant.const 0
  · intro a s ha ih
    have e : (fun g => Ideal.Quotient.mk (I ^ N) (∑ i ∈ insert a s, f i g)) =
        fun g => Ideal.Quotient.mk (I ^ N) (f a g) + Ideal.Quotient.mk (I ^ N) (∑ i ∈ s, f i g) :=
      funext fun g => by rw [Finset.sum_insert ha, map_add]
    rw [e]
    exact (h a N).comp₂ ih _
private theorem psi_cont {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n) (v : F.Vl) (i : Fin n) :
    AdicCont (IsLocalRing.maximalIdeal x.A) fun g => (x.ψ v i g : x.A) := by
  have e : (fun g => (x.ψ v i g : x.A)) = fun g => ∑ q, (∑ p, (((x.w v)⁻¹ : GL (Fin n) x.A) : Matrix (Fin n) (Fin n) x.A) i p *
      mat x.ρ (F.φ v g) p q) * (x.w v : Matrix (Fin n) (Fin n) x.A) q i := funext fun g => ((x.tri v g).2 i).symm
  rw [e]
  exact adic_sum _ fun q => adic_mul (adic_sum _ fun p => adic_mul (fun N => IsLocallyConstant.const _)
    fun N => (x.cont p q N).comp_continuous (F.φ_cont v)) fun N => IsLocallyConstant.const _
private theorem pair_count {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n) (v : F.Vl) (d : ℕ)
    (hL : LocCount (F.Gv v) (F.ε.comp (F.η.ker.subtype.comp (F.φ v))) d) (i j : Fin n) (hij : i < j) :
    ∃ C : ℕ, ∀ m, {z : F.Gv v → x.Am m | IsLocallyConstant z ∧ ∀ g h, z (g * h) =
        z g + ((x.ψ v i g : x.A) * (x.ψ v j g⁻¹ : x.A)) • z h}.Finite ∧
      {z : F.Gv v → x.Am m | IsLocallyConstant z ∧ ∀ g h, z (g * h) =
        z g + ((x.ψ v i g : x.A) * (x.ψ v j g⁻¹ : x.A)) • z h}.ncard ≤ Nat.card x.K ^ (m * (1 + d) + C) := by
  let χ : F.Gv v →* x.Aˣ := x.ψ v i * (x.ψ v j)⁻¹
  have hχ : ∀ g, ((χ g : x.Aˣ) : x.A) = (x.ψ v i g : x.A) * (x.ψ v j g⁻¹ : x.A) := by
    intro g
    simp [χ, map_inv]
  have hcont : AdicCont (IsLocalRing.maximalIdeal x.A) fun g => ((χ g : x.Aˣ) : x.A) := by
    have hinv : AdicCont (IsLocalRing.maximalIdeal x.A) fun g : F.Gv v => (x.ψ v j g⁻¹ : x.A) :=
      fun N => (psi_cont x v j N).comp_continuous continuous_inv
    have := adic_mul (psi_cont x v i) hinv
    simp_rw [hχ]
    exact this
  have hne : ∃ g, ((χ g : x.Aˣ) : x.A) ≠
      algebraMap ℤ_[l] x.A ((F.ε.comp (F.η.ker.subtype.comp (F.φ v)) g : ℤ_[l]ˣ) : ℤ_[l]) := by
    by_contra hall
    push_neg at hall
    apply (x.N1 v).2 i j hij
    refine MonoidHom.ext fun g => Units.ext ?_
    have h1 := hall g
    rw [hχ] at h1
    have h2 : ((x.ψ v j g : x.Aˣ) : x.A) * (x.ψ v j g⁻¹ : x.A) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have h3 : ((F.eps ℤ_[l] x.A ((F.φ v) g) : x.Aˣ) : x.A) =
        algebraMap ℤ_[l] x.A ((F.ε.comp (F.η.ker.subtype.comp (F.φ v)) g : ℤ_[l]ˣ) : ℤ_[l]) := by
      rfl
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul]
    rw [h3, ← h1]
    linear_combination (-((x.ψ v i g : x.Aˣ) : x.A)) * h2
  obtain ⟨C, hC⟩ := oneCount l F n x (F.Gv v) _ d χ hL hcont hne
  refine ⟨C, fun m => ?_⟩
  simp only [hχ] at hC
  exact hC m
private theorem crd_coc {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} {x : NP F n} (k : Kap x) (X : Type) [CommRing X]
    [Algebra x.A X] (v : F.Vl) (o : Option (Fin k.g)) (i j : Fin n) (β : k.Zb X v)
    (hB : ∀ g p q, i ≤ p → q ≤ j → (p ≠ i ∨ q ≠ j) →
      (k.wi1 X v * (β.1 g : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v) p q = 0) :
    IsLocallyConstant (crd k X v o i j β) ∧ ∀ g h, crd k X v o i j β (g * h) =
      crd k X v o i j β g + ((x.ψ v i g : x.A) * (x.ψ v j g⁻¹ : x.A)) • crd k X v o i j β h := by
  obtain ⟨hlc, hcoc, -, -⟩ := β.2
  have hρ := UpperTheory.V.Pa.rho1 l F n x k X
  have ht := (UpperTheory.V.Pa.tri l F n x k X v).1
  have hw' : ∀ M : Matrix (Fin n) (Fin n) (DD X k.g), k.w1 X v * (k.wi1 X v * M) = M := by
    intro M
    rw [← mul_assoc, (hρ.2.2.2.1 v).2, one_mul]
  refine ⟨?_, ?_⟩
  · exact hlc.comp fun b : k.M1 X =>
      co X o ((k.wi1 X v * (b : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v) i j)
  · intro g h
    show co X o ((k.wi1 X v * (β.1 (g * h) : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v) i j) =
      co X o ((k.wi1 X v * (β.1 g : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v) i j) +
      ((x.ψ v i g : x.A) * (x.ψ v j g⁻¹ : x.A)) •
        co X o ((k.wi1 X v * (β.1 h : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v) i j)
    rw [hcoc g h]
    have hsplit : k.wi1 X v * (k.ρ1 X (F.φ v g) * (β.1 h : Matrix (Fin n) (Fin n) (DD X k.g)) *
        k.ρ1 X (F.φ v g)⁻¹) * k.w1 X v =
        (k.wi1 X v * k.ρ1 X (F.φ v g) * k.w1 X v) *
          (k.wi1 X v * (β.1 h : Matrix (Fin n) (Fin n) (DD X k.g)) * k.w1 X v) *
          (k.wi1 X v * k.ρ1 X (F.φ v g⁻¹) * k.w1 X v) := by
      rw [map_inv]
      simp only [mul_assoc, hw']
    rw [mul_add, add_mul, Matrix.add_apply, map_add, hsplit,
      conj_entry _ _ _ (ht g).1 (ht g⁻¹).1 i j (hB h), (ht g).2.1 i, (ht g⁻¹).2.1 j, co_mul]
private theorem entry_zero {X : Type} [CommRing X] {n g : ℕ} {ty : Fin n → Bool} (B : Matrix (Fin n) (Fin n) (DD X g))
    (h1 : ∀ i j, j < i → B i j = 0) (h2 : TyPat ty B) (p q : Fin n)
    (h : ∀ t : Idx ty g, (pos t).2 = (p, q) → co X (pos t).1 (B (pos t).2.1 (pos t).2.2) = 0) : B p q = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := h2 p q
  rcases lt_trichotomy p q with c | rfl | c
  · by_cases s : ty p = ty q
    · exact DD.ext (h (.inr (.inl ⟨(p, q), c, s⟩)) rfl) (a3 s) a1 a2
    · exact DD.ext (a4 s) (funext fun m => h (.inr (.inr (m, ⟨(p, q), c, s⟩))) rfl) a1 a2
  · exact DD.ext (h (.inl p) rfl) (a3 rfl) a1 a2
  · exact h1 p q c
end

set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (n : ℕ) (x : NP F n) (k : Kap x) (v : F.Vl) (d d' : ℕ), LocCount (F.Gv v) (F.ε.comp (F.η.ker.subtype.comp (F.φ v))) d → LocAb l (F.Gv v) (F.Iv v) d' → ∃ C : ℕ, ∀ m, Finite (k.Zb (x.Am m) v) ∧ Nat.card (k.Zb (x.Am m) v) ≤ Nat.card x.K ^ (m * (n * (d' + 1) + nu n x.a k.g * (1 + d)) + C) := by
  intro l _ F n x k v d d' hL hA
  classical
  have hpc : ∀ p : Fin n × Fin n, p.1 < p.2 → ∃ C : ℕ, ∀ m,
      {z : F.Gv v → x.Am m | IsLocallyConstant z ∧ ∀ g h, z (g * h) =
        z g + ((x.ψ v p.1 g : x.A) * (x.ψ v p.2 g⁻¹ : x.A)) • z h}.Finite ∧
      {z : F.Gv v → x.Am m | IsLocallyConstant z ∧ ∀ g h, z (g * h) =
        z g + ((x.ψ v p.1 g : x.A) * (x.ψ v p.2 g⁻¹ : x.A)) • z h}.ncard ≤
        Nat.card x.K ^ (m * (1 + d) + C) :=
    fun p hp => pair_count x v d hL p.1 p.2 hp
  let Cof : Idx (x.ty v) k.g → ℕ := fun t => match t with
    | .inl _ => 0
    | .inr (.inl p) => Classical.choose (hpc p.1 p.2.1)
    | .inr (.inr p) => Classical.choose (hpc p.2.1 p.2.2.1)
  refine ⟨∑ t, Cof t, fun m => ?_⟩
  let B : k.Zb (x.Am m) v → F.Gv v → Matrix (Fin n) (Fin n) (DD (x.Am m) k.g) := fun z g =>
    k.wi1 (x.Am m) v * ((z.1 g : k.M1 (x.Am m)) : Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)) *
      k.w1 (x.Am m) v
  have hBtri : ∀ z g, ∀ i j, j < i → B z g i j = 0 := fun z g => z.2.2.2.1 g
  have hBty : ∀ z g, TyPat (x.ty v) (B z g) := fun z g =>
    ((UpperTheory.V.Pa.tri l F n x k (x.Am m) v).2 _).mp (z.1 g).2
  let Sh : Set (F.Gv v → x.Am m) := {z | IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + z h) ∧
    ∀ g ∈ muG l (F.Gv v), z g = 0}
  let Sp : Fin n → Fin n → Set (F.Gv v → x.Am m) := fun i j => {z | IsLocallyConstant z ∧ ∀ g h,
    z (g * h) = z g + ((x.ψ v i g : x.A) * (x.ψ v j g⁻¹ : x.A)) • z h}
  let P : Idx (x.ty v) k.g → Set (F.Gv v → x.Am m) := fun t => match t with
    | .inl _ => Sh
    | .inr (.inl p) => Sp p.1.1 p.1.2
    | .inr (.inr p) => Sp p.2.1.1 p.2.1.2
  let ht : Idx (x.ty v) k.g → ℕ := fun t => ((pos t).2.2 : ℕ) - (pos t).2.1
  let f : Idx (x.ty v) k.g → k.Zb (x.Am m) v →+ (F.Gv v → x.Am m) := fun t =>
    crd k (x.Am m) v (pos t).1 (pos t).2.1 (pos t).2.2
  have h0 : ∀ z, (∀ t, f t z = 0) → z = 0 := by
    intro z hz
    have hBz : ∀ g, B z g = 0 := by
      intro g
      exact Matrix.ext fun p q => entry_zero _ (hBtri z g) (hBty z g) p q fun t _ => congrFun (hz t) g
    apply Subtype.ext
    funext g
    apply Subtype.ext
    have hρ := (UpperTheory.V.Pa.rho1 l F n x k (x.Am m)).2.2.2.1 v
    have e : ((z.1 g : k.M1 (x.Am m)) : Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)) =
        k.w1 (x.Am m) v * B z g * k.wi1 (x.Am m) v := by
      simp only [B, ← mul_assoc, hρ.2, one_mul]
      rw [mul_assoc, hρ.2, mul_one]
    rw [e, hBz g, mul_zero, zero_mul]
    rfl
  have hP : ∀ t, (P t).Finite := by
    intro t
    rcases t with i | p | ⟨o, p⟩
    · exact (homCount l F n x _ (F.Iv v) d' m hA).1
    · exact ((Classical.choose_spec (hpc p.1 p.2.1)) m).1
    · exact ((Classical.choose_spec (hpc p.1 p.2.1)) m).1
  have hf : ∀ t z, (∀ t', ht t' < ht t → f t' z = 0) → f t z ∈ P t := by
    intro t z hz
    have hB : ∀ g p q, (pos t).2.1 ≤ p → q ≤ (pos t).2.2 → (p ≠ (pos t).2.1 ∨ q ≠ (pos t).2.2) →
        B z g p q = 0 := by
      intro g p q hp hq hne
      by_cases hqp : q < p
      · exact hBtri z g p q hqp
      · refine entry_zero _ (hBtri z g) (hBty z g) p q fun t' ht' => ?_
        have e1 : (pos t').2.1 = p := congrArg Prod.fst ht'
        have e2 : (pos t').2.2 = q := congrArg Prod.snd ht'
        have a1 : ((pos t).2.1 : ℕ) ≤ (p : ℕ) := hp
        have a2 : (q : ℕ) ≤ ((pos t).2.2 : ℕ) := hq
        have a3 : (p : ℕ) ≤ (q : ℕ) := not_lt.mp hqp
        have a4 : (p : ℕ) ≠ (pos t).2.1 ∨ (q : ℕ) ≠ (pos t).2.2 :=
          hne.imp (fun h e => h (Fin.ext e)) (fun h e => h (Fin.ext e))
        have hlt : ht t' < ht t := by
          show ((pos t').2.2 : ℕ) - (pos t').2.1 < ((pos t).2.2 : ℕ) - (pos t).2.1
          rw [e1, e2]
          omega
        exact congrFun (hz t' hlt) g
    obtain ⟨hlc, hcoc⟩ := crd_coc k (x.Am m) v (pos t).1 (pos t).2.1 (pos t).2.2 z hB
    rcases t with i | p | ⟨o, p⟩
    · refine ⟨hlc, fun g h => ?_, fun g hg => ?_⟩
      · have e := hcoc g h
        have one : (x.ψ v i g : x.A) * (x.ψ v i g⁻¹ : x.A) = 1 := by
          rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        rw [show ((x.ψ v (pos (Sum.inl i)).2.1 g : x.A) * (x.ψ v (pos (Sum.inl i)).2.2 g⁻¹ : x.A)) = 1
          from one, one_smul] at e
        exact e
      · obtain ⟨-, -, -, hmu⟩ := z.2
        have e : B z g i i = 0 := hmu g hg i
        show (B z g i i).a = 0
        rw [e]
        rfl
    · exact ⟨hlc, hcoc⟩
    · exact ⟨hlc, hcoc⟩
  obtain ⟨hfin, hcard⟩ := filt_ht ht f P h0 hP hf
  refine ⟨hfin, hcard.trans ?_⟩
  have hK : 0 < Nat.card x.K := Nat.card_pos
  let base : Idx (x.ty v) k.g → ℕ := fun t => match t with
    | .inl _ => m * (d' + 1)
    | .inr _ => m * (1 + d)
  calc ∏ t, (P t).ncard ≤ ∏ t, Nat.card x.K ^ (base t + Cof t) := by
        refine Finset.prod_le_prod' fun t _ => ?_
        rcases t with i | p | ⟨o, p⟩
        · simpa [base, Cof] using (homCount l F n x _ (F.Iv v) d' m hA).2
        · exact ((Classical.choose_spec (hpc p.1 p.2.1)) m).2
        · exact ((Classical.choose_spec (hpc p.1 p.2.1)) m).2
    _ = Nat.card x.K ^ (∑ t, (base t + Cof t)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ Nat.card x.K ^ (m * (n * (d' + 1) + nu n x.a k.g * (1 + d)) + ∑ t, Cof t) := by
        apply Nat.pow_le_pow_right hK
        rw [Finset.sum_add_distrib]
        apply Nat.add_le_add_right
        obtain ⟨-, hnu, -, -⟩ := UpperTheory.V.Pa.tyCard l F n x v k.g
        have s1 : ∑ t : Idx (x.ty v) k.g, base t = n * (m * (d' + 1)) +
            (Fintype.card {p : Fin n × Fin n // p.1 < p.2 ∧ x.ty v p.1 = x.ty v p.2} +
              k.g * Fintype.card {p : Fin n × Fin n // p.1 < p.2 ∧ x.ty v p.1 ≠ x.ty v p.2}) *
              (m * (1 + d)) := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [base, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          ring
        rw [s1, Fintype.card_subtype, Fintype.card_subtype, hnu]
        apply le_of_eq
        ring
end UpperTheory.V.Pa
