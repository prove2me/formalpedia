-- Prove2me | solution 1 for UpperTheory.V.Ws.smallCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:47:11.845386+00:00
-- url     : https://prove2.me/submissions/c0a0f763-2f6a-416e-957e-11d750e93347

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_71.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_SmallExt
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_74.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ClSub
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_88.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_SmallCo
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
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
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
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
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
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
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_22.hex_92.Thm_UpperTheory_V_CA_cl_sub
import Theorems.hex_d2.hex_e6.Thm_UpperTheory_V_HV_coefSup
import Theorems.hex_5f.hex_95.Thm_UpperTheory_V_HV_exists_coef
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_7f.hex_5e.Thm_UpperTheory_V_Ws_smallExt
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
private theorem exists_map_eq_algebraMap_padicInt_of_isDvr {l : ℕ} [Fact l.Prime] (𝔞 : Amb l) {A : Type} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (f : A →+* 𝔞.V) (hf : 𝔞.IsDvr f) (c : Coef l) (t : ℤ_[l]) :
    ∃ a : A, f a = 𝔞.a c (algebraMap ℤ_[l] c.O t) := by
  classical
  haveI := c.dvr
  haveI := hf.loc
  haveI := 𝔞.loc c
  haveI := hf.complete
  have hlc : ((l : ℕ) : c.O) ∈ maximalIdeal c.O := (UpperTheory.V.abelian₂.dvr_finite l c.O).2.2.1
  have hlA : ((l : ℕ) : A) ∈ maximalIdeal A := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 : IsUnit (𝔞.a c ((l : ℕ) : c.O)) := by
      have := hu.map f
      rwa [map_natCast, ← map_natCast (𝔞.a c)] at this
    have h2 := isUnit_of_map_unit (𝔞.a c) _ h1
    rw [mem_maximalIdeal, mem_nonunits_iff] at hlc
    exact hlc h2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hmax : maximalIdeal A = Ideal.span {π} := hπ.maximalIdeal_eq
  obtain ⟨q, hq⟩ : ∃ q : A, ((l : ℕ) : A) = π * q := by
    rw [hmax, Ideal.mem_span_singleton'] at hlA
    obtain ⟨a, ha⟩ := hlA
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have hdvd : ∀ m k : ℕ, m ≤ k → ((l : ℤ) ^ m ∣ ((t.appr k : ℕ) : ℤ) - ((t.appr m : ℕ) : ℤ)) := by
    intro m k hmk
    haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    have e1 : PadicInt.toZModPow m t = PadicInt.toZModPow m ((t.appr m : ℕ) : ℤ_[l]) := by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact PadicInt.appr_spec m t
    have e2 : PadicInt.toZModPow m t = PadicInt.toZModPow m ((t.appr k : ℕ) : ℤ_[l]) := by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hmk) (PadicInt.appr_spec k t)
    rw [e1] at e2
    simp only [map_natCast] at e2
    have e3 : (((((t.appr k : ℕ) : ℤ) - ((t.appr m : ℕ) : ℤ)) : ℤ) : ZMod (l ^ m)) = 0 := by
      push_cast
      rw [e2, sub_self]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (l ^ m)).mp e3
    exact_mod_cast this
  have hcau : ∀ {m k : ℕ}, m ≤ k → ((t.appr m : ℕ) : A) ≡ ((t.appr k : ℕ) : A)
      [SMOD (maximalIdeal A) ^ m • (⊤ : Submodule A A)] := by
    intro m k hmk
    rw [SModEq.sub_mem]
    obtain ⟨z, hz⟩ := hdvd m k hmk
    have hcast : ((t.appr m : ℕ) : A) - ((t.appr k : ℕ) : A) = -(((l : ℕ) : A) ^ m * (z : A)) := by
      have := congrArg (fun w : ℤ => (w : A)) hz
      push_cast at this
      rw [← this]
      ring
    have hmem : ((t.appr m : ℕ) : A) - ((t.appr k : ℕ) : A) ∈ (maximalIdeal A) ^ m := by
      rw [hcast]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hlA m))
    simpa using Submodule.smul_mem_smul hmem (Submodule.mem_top : (1 : A) ∈ ⊤)
  obtain ⟨μ, hμ⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal A) A) hcau
  set d : 𝔞.V := f μ - 𝔞.a c (algebraMap ℤ_[l] c.O t) with hd_def
  have hdk : ∀ k : ℕ, ∃ v : 𝔞.V, d = f π ^ k * v := by
    intro k
    have h1 : μ - ((t.appr k : ℕ) : A) ∈ Ideal.span {π ^ k} := by
      rw [← Ideal.span_singleton_pow, ← hmax]
      have := (SModEq.sub_mem.mp (hμ k))
      rw [Ideal.smul_eq_mul, Ideal.mul_top] at this
      have := neg_mem this
      simpa using this
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k t)
    refine ⟨f w - f q ^ k * 𝔞.a c (algebraMap ℤ_[l] c.O w'), ?_⟩
    have hl : ((l : ℕ) : 𝔞.V) = f π * f q := by rw [← map_natCast f, hq, map_mul]
    have e1 : f μ = f ((t.appr k : ℕ) : A) + f (w * π ^ k) := by rw [hw]; simp
    have e2 : 𝔞.a c (algebraMap ℤ_[l] c.O t) = 𝔞.a c (algebraMap ℤ_[l] c.O ((t.appr k : ℕ) : ℤ_[l]))
        + 𝔞.a c (algebraMap ℤ_[l] c.O (w' * (l : ℤ_[l]) ^ k)) := by
      rw [hw', ← map_add, ← map_add]; simp
    rw [hd_def, e1, e2]
    simp only [map_natCast, map_mul, map_pow]
    rw [hl]
    ring
  have hd0 : d = 0 := by
    by_contra hd
    have hinj : Function.Injective 𝔞.toK := fun a b h => Subtype.ext h
    obtain ⟨p, hp0, hp⟩ := hf.alg (𝔞.toK d)
    have hp' : Polynomial.eval₂ f d p = 0 := by
      rw [← Polynomial.hom_eval₂] at hp
      exact (map_eq_zero_iff _ hinj).mp hp
    obtain ⟨r, hr, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
    simp only [map_zero, sub_zero] at hr hndvd
    have hr0 : r.coeff 0 ≠ 0 := fun h => hndvd (Polynomial.X_dvd_iff.mpr h)
    have hev : Polynomial.eval₂ f d r = 0 := by
      rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hp'
      rcases mul_eq_zero.mp hp' with h | h
      · exact absurd (pow_eq_zero_iff'.mp h).1 hd
      · exact h
    obtain ⟨s, hs⟩ := Polynomial.X_dvd_sub_C (p := r)
    have hc : f (r.coeff 0) = -(d * Polynomial.eval₂ f d s) := by
      have := congrArg (Polynomial.eval₂ f d) hs
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, hev] at this
      linear_combination -this
    obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hπ
    obtain ⟨v, hv⟩ := hdk (e + 1)
    have hfπ : f π ≠ 0 := (map_ne_zero_iff f hf.inj).mpr hπ.ne_zero
    have key : f π ^ e * (f (u : A) + f π * (v * Polynomial.eval₂ f d s)) = 0 := by
      rw [hu, map_mul, map_pow] at hc
      linear_combination hc - (Polynomial.eval₂ f d s) * hv
    rcases mul_eq_zero.mp key with h | h
    · exact pow_ne_zero _ hfπ h
    · have hu' : IsUnit (f π * (v * Polynomial.eval₂ f d s)) := by
        have : f π * (v * Polynomial.eval₂ f d s) = -f (u : A) := by linear_combination h
        rw [this]
        exact ((u.isUnit).map f).neg
      exact hπ.not_isUnit (isUnit_of_map_unit f π (isUnit_of_mul_isUnit_left hu'))
  exact ⟨μ, sub_eq_zero.mp hd0⟩
private theorem exists_coef_forall_sub_mem_maximalIdeal_of_isDvr {l : ℕ} [Fact l.Prime] (𝔞 : Amb l) {A : Type} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (f : A →+* 𝔞.V) (hf : 𝔞.IsDvr f) :
    ∃ c₁ : Coef l, ∀ c' : Coef l, c₁.O ≤ c'.O → ∀ x : A, ∃ z : c'.O,
      f x - 𝔞.a c' z ∈ maximalIdeal 𝔞.V := by
  classical
  haveI := hf.fin
  haveI := hf.loc
  haveI : Fintype (ResidueField A) := Fintype.ofFinite _
  choose rep hrep using IsLocalRing.residue_surjective (R := A)
  choose cc y hy using fun r : ResidueField A => 𝔞.alg (f (rep r))
  have hub : ∀ s : Finset (ResidueField A), ∃ c : Coef l, ∀ r ∈ s, (cc r).O ≤ c.O := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨c, -⟩ := UpperTheory.V.HV.exists_coef l 1
      exact ⟨c, by simp⟩
    | insert r s hr ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c'', h1, h2⟩ := (UpperTheory.V.HV.coefSup l).1 (cc r) c
      refine ⟨c'', fun r' hr' => ?_⟩
      rcases Finset.mem_insert.mp hr' with rfl | h
      · exact h1
      · exact (hc r' h).trans h2
  obtain ⟨c₁, hc₁⟩ := hub Finset.univ
  refine ⟨c₁, fun c' hc' x => ?_⟩
  have hle : (cc (residue A x)).O ≤ c'.O := (hc₁ _ (Finset.mem_univ _)).trans hc'
  refine ⟨Subalgebra.inclusion hle (y (residue A x)), ?_⟩
  rw [𝔞.compat]
  have h1 : x - rep (residue A x) ∈ maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hrep, sub_self]
  have h2 : f (x - rep (residue A x)) ∈ maximalIdeal 𝔞.V := map_nonunit f _ h1
  have := Ideal.add_mem _ h2 (hy (residue A x))
  rw [map_sub] at this
  convert this using 1
  ring
private theorem exists_finset_coef_mem_subfield_closure_of_isDvr {l : ℕ} [Fact l.Prime] (𝔞 : Amb l) {A : Type} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (f : A →+* 𝔞.V) (hf : 𝔞.IsDvr f) (c : Coef l) :
    ∃ s : Finset 𝔞.K, ∀ y : c.O,
      𝔞.toK (𝔞.a c y) ∈ Subfield.closure (Set.range (𝔞.toK.comp f) ∪ ↑s) := by
  classical
  haveI := c.fin
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := ℤ_[l]) (M := c.O)
  refine ⟨Finset.univ.image (fun i => 𝔞.toK (𝔞.a c (b i))), fun y => ?_⟩
  have hy : y ∈ Submodule.span ℤ_[l] (Set.range b) := by rw [hb]; trivial
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Subfield.subset_closure
      (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  | zero => rw [map_zero, map_zero]; exact Subfield.zero_mem _
  | add x z _ _ hx hz => rw [map_add, map_add]; exact Subfield.add_mem _ hx hz
  | smul t x _ hx =>
    rw [Algebra.smul_def, map_mul, map_mul]
    refine Subfield.mul_mem _ ?_ hx
    obtain ⟨a, ha⟩ := exists_map_eq_algebraMap_padicInt_of_isDvr 𝔞 f hf c t
    exact Subfield.subset_closure (Or.inl ⟨a, by simp [ha]⟩)
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] (𝔞 : Amb l) {ι Γ : Type} [Group Γ] [TopologicalSpace Γ] (P : PD ι Γ 𝔞.V), 𝔞.Small P →
      ∃ c₁ : Coef l, ∀ c' : Coef l, c₁.O ≤ c'.O → ∃ (R : Type) (_ : CommRing R) (_ : Algebra c'.O R) (_ : IsCO c'.O R) (f : R →+* 𝔞.V) (Q : PD ι Γ R),
        Function.Injective f ∧ f.comp (algebraMap c'.O R) = 𝔞.a c' ∧ (residue 𝔞.V).comp f = (𝔞.j c').comp (res c'.O R : R →+* ResidueField c'.O) ∧
        Q.Cont (maximalIdeal R) ∧ Q.map f = P := by
  intro l _ 𝔞 ι Γ _ _ P hP
  obtain ⟨A, _, _, _, f, P₁, hf, hP₁, rfl⟩ := hP
  obtain ⟨c₁, hc₁⟩ := exists_coef_forall_sub_mem_maximalIdeal_of_isDvr 𝔞 f hf
  refine ⟨c₁, fun c' hc' => ?_⟩
  obtain ⟨s, hs⟩ := exists_finset_coef_mem_subfield_closure_of_isDvr 𝔞 f hf c'
  obtain ⟨A', _, _, _, f', g, hf', hfg, hcl⟩ := UpperTheory.V.Ws.smallExt 𝔞 A f hf s
  haveI := hf'.loc
  haveI := hf.loc
  haveI := 𝔞.loc c'
  haveI := hf'.fin
  haveI := c'.dvr
  have hmem : ∀ y : c'.O, 𝔞.a c' y ∈ f'.range := fun y => hcl _ (hs y)
  let e : A' ≃+* f'.range := RingEquiv.ofBijective f'.rangeRestrict
    ⟨fun x y h => hf'.inj (congrArg Subtype.val h), f'.rangeRestrict_surjective⟩
  let φ : c'.O →+* A' := (e.symm : f'.range →+* A').comp ((𝔞.a c').codRestrict f'.range hmem)
  have hφ : ∀ y, f' (φ y) = 𝔞.a c' y := by
    intro y
    have : f'.rangeRestrict (φ y) = (𝔞.a c').codRestrict f'.range hmem y := e.apply_symm_apply _
    exact congrArg Subtype.val this
  letI : Algebra c'.O A' := φ.toAlgebra
  have hloc : IsLocalHom (algebraMap c'.O A') := ⟨fun y hy => by
    have : IsUnit (𝔞.a c' y) := by rw [← hφ]; exact hy.map f'
    exact isUnit_of_map_unit (𝔞.a c') y this⟩
  have hcl' : UpperTheory.V.CA.IsCL c'.O A' := ⟨inferInstance, hf'.complete, hloc, Module.Finite.of_finite⟩
  obtain ⟨S, hSmem, -, hco, hpow⟩ := UpperTheory.V.CA.cl_sub c'.O A' hcl'
  haveI := hco
  have hmV : ∀ u : A', u ∈ maximalIdeal A' → f' u ∈ maximalIdeal 𝔞.V := fun u hu => map_nonunit f' u hu
  have hmS : ∀ u : S, u ∈ maximalIdeal S → f' u ∈ maximalIdeal 𝔞.V := by
    intro u hu
    apply hmV
    have := (hpow 1 u).mp (by simpa using hu)
    simpa using this
  have hgS : ∀ x : A, g x ∈ S := by
    intro x
    rw [hSmem]
    obtain ⟨z, hz⟩ := hc₁ c' hc' x
    refine ⟨z, ?_⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map f'
    rw [map_sub, ← RingHom.comp_apply f' g, hfg, show f' (algebraMap c'.O A' z) = 𝔞.a c' z from hφ z] at this
    rw [mem_maximalIdeal, mem_nonunits_iff] at hz
    exact hz this
  let g' : A →+* S := g.codRestrict S hgS
  have hg'm : ∀ x : A, x ∈ maximalIdeal A → g' x ∈ maximalIdeal S := by
    intro x hx
    have h1 : g x ∈ maximalIdeal A' := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have := hu.map f'
      rw [← RingHom.comp_apply f' g, hfg] at this
      exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp (map_nonunit f x hx))) this
    have := (hpow 1 (g' x)).mpr (by rw [pow_one]; exact h1)
    rwa [pow_one] at this
  refine ⟨S, inferInstance, inferInstance, hco, f'.comp S.val.toRingHom, P₁.map g', ?_, ?_, ?_, ?_, ?_⟩
  · exact hf'.inj.comp Subtype.val_injective
  · exact RingHom.ext fun y => hφ y
  · ext x
    obtain ⟨a, ha⟩ := UpperTheory.V.Alg.IsCO.res_surj (O := c'.O) x
    have hres0 : UpperTheory.V.Alg.res c'.O S (x - algebraMap c'.O S a) = 0 := by
      simp [UpperTheory.V.Alg.res, (IsLocalRing.residue_eq_zero_iff _).mpr ha]
    have hrx : UpperTheory.V.Alg.res c'.O S x = residue c'.O a := by
      have := hres0
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
      rw [this, IsLocalRing.ResidueField.algebraMap_eq]
    have hfx : residue 𝔞.V (f' (x : A')) = residue 𝔞.V (𝔞.a c' a) := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      have h3 : f' ((x : A') - ((algebraMap c'.O S a : S) : A')) ∈ maximalIdeal 𝔞.V := hmS _ ha
      rw [map_sub, show f' ((algebraMap c'.O S a : S) : A') = 𝔞.a c' a from hφ a] at h3
      exact h3
    show residue 𝔞.V (f' (x : A')) = 𝔞.j c' (UpperTheory.V.Alg.res c'.O S x)
    rw [hrx, hfx]
    simp [UpperTheory.V.Ws.Amb.j, IsLocalRing.ResidueField.map_residue]
  · intro i j N
    have hker : (maximalIdeal A) ^ N ≤ Ideal.comap g' ((maximalIdeal S) ^ N) :=
      (Ideal.pow_right_mono (fun x hx => hg'm x hx) N).trans (Ideal.le_comap_pow g' N)
    let ψ : A ⧸ (maximalIdeal A) ^ N →+* S ⧸ (maximalIdeal S) ^ N :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp g')
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hker hx))
    exact (hP₁ i j N).comp ψ
  · rw [← hfg]
    rfl
end UpperTheory.V.Ws
