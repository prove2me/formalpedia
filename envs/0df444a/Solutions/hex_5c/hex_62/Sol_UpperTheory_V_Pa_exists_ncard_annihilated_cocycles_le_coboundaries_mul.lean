-- Prove2me | solution 1 for UpperTheory.V.Pa.exists_ncard_annihilated_cocycles_le_coboundaries_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:50:12.219122+00:00
-- url     : https://prove2.me/submissions/60b2d567-23c3-456f-b9fd-1765f13c8fda

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_1d.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_SolCnt
import Definitions.hex_b3.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_FinTwLc
import Definitions.hex_e5.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_DdSumZero
import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_83.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_ExistsNcardAnnihilatedCocyclesLeCoboundariesMul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_2b.hex_58.Thm_Formalism_L2_Col_Sizes_a_pos
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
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
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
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
import Theorems.hex_81.hex_7b.Thm_GlobalTheory_Published_TameSymbol_of_equiv
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
import Theorems.hex_51.hex_42.Thm_UpperTheory_V_Pa_adEx
import Theorems.hex_11.hex_e3.Thm_UpperTheory_V_Pa_adicLC
import Theorems.hex_d1.hex_65.Thm_UpperTheory_V_Pa_finAm
import Theorems.hex_53.hex_19.Thm_UpperTheory_V_Pa_finTw
import Theorems.hex_10.hex_78.Thm_UpperTheory_V_Pa_ok1
import Theorems.hex_e0.hex_bd.Thm_UpperTheory_V_Pa_rho1
import Theorems.hex_60.hex_65.Thm_UpperTheory_V_Pa_solCnt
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
private theorem dg_mem {A C : Type} [CommRing A] [AddCommGroup C] [Module A C] (a : A) (x : C) :
    x ∈ (Ideal.span {a} • ⊤ : Submodule A C) ↔ ∃ c, a • c = x := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp
private theorem dg_equiv {A C D : Type} [CommRing A] [AddCommGroup C] [Module A C] [AddCommGroup D] [Module A D]
    (R : C →ₗ[A] D) (T S : Submodule A C) (h : LinearMap.ker R = T) : Nonempty (S.map T.mkQ ≃ (R '' S : Set D)) := by
  have hi : Function.Injective (T.liftQ R h.ge) := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ h.le
  have e := Submodule.equivMapOfInjective _ hi (S.map T.mkQ)
  rw [← Submodule.map_comp, Submodule.liftQ_mkQ] at e
  exact ⟨e.toEquiv⟩
private theorem dg_abs (A P G ι : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (IsLocalRing.ResidueField A)] [AddCommGroup P] [Module A P] [TopologicalSpace G] (t : A)
    (Pm : ℕ → Type) [∀ m, AddCommGroup (Pm m)] [∀ m, Module A (Pm m)] (red : ∀ m, P →ₗ[A] Pm m)
    (Φ : (G → P) →ₗ[A] (ι → P)) (B : Submodule A (G → P)) (Z Bm : ∀ m, Set (G → Pm m))
    (ht : Irreducible t) (hA : IsAdicComplete (Ideal.span {t}) A)
    (hsurj : ∀ m, Function.Surjective (red m)) (hker : ∀ m p, red m p = 0 ↔ ∃ p', t ^ m • p' = p)
    (htf : ∀ p : P, t • p = 0 → p = 0) (hsep : ∀ p, (∀ m, red m p = 0) → p = 0)
    (hcomp : ∀ u : ℕ → P, (∀ m n, m ≤ n → red m (u m) = red m (u n)) → ∃ L, ∀ m, red m (u m) = red m L)
    (hZ : ∀ m (f : G → P), (red m ∘ f) ∈ Z m ↔ IsLocallyConstant (red m ∘ f) ∧ ∀ i, red m (Φ f i) = 0)
    (hZ1 : (Z 1).Finite) (hBm : ∀ m, (Bm m).Finite)
    (hB : ∀ b ∈ B, Φ b = 0 ∧ ∀ m, red m ∘ b ∈ Bm m)
    (hdet : ∀ f : G → P, (∀ m, IsLocallyConstant (red m ∘ f)) → Φ f = 0 → ∃ s : ℕ, t ^ s • f ∈ B) :
    ∃ e : ℕ, ∀ m, (Z m).ncard ≤ (Bm m).ncard * Nat.card (IsLocalRing.ResidueField A) ^ e := by
  have htf' : ∀ (n : ℕ) (y : P), t ^ n • y = 0 → y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => exact fun y hy => htf y (ih _ (by rw [smul_smul, ← pow_succ, hy]))
  let C : Submodule A (G → P) :=
    { carrier := {f | ∀ m, IsLocallyConstant (red m ∘ f)}
      add_mem' := fun {a b} ha hb m => by
        have : red m ∘ (a + b) = red m ∘ a + red m ∘ b := by funext g; simp
        rw [this]; exact (ha m).add (hb m)
      zero_mem' := fun m => by
        have : red m ∘ (0 : G → P) = fun _ => 0 := by funext g; simp
        rw [this]; exact IsLocallyConstant.const _
      smul_mem' := fun c a ha m => by
        have : red m ∘ (c • a) = (fun y => c • y) ∘ (red m ∘ a) := by funext g; simp
        rw [this]; exact (ha m).comp _ }
  have mC' : ∀ m (y : ι → P), y ∈ (Ideal.span {t ^ m} • ⊤ : Submodule A (ι → P)) ↔ ∀ i, red m (y i) = 0 := by
    intro m y
    rw [dg_mem]
    simp only [hker]
    exact ⟨fun ⟨c, hc⟩ i => ⟨c i, congrFun hc i⟩, fun h => by choose c hc using h; exact ⟨c, funext hc⟩⟩
  have mC : ∀ m (f : C), f ∈ (Ideal.span {t ^ m} • ⊤ : Submodule A C) ↔ ∀ g, red m (f.1 g) = 0 := by
    intro m f
    rw [dg_mem]
    simp only [hker]
    refine ⟨fun ⟨c, hc⟩ i => ⟨c.1 i, congrFun (congrArg Subtype.val hc) i⟩, fun h => ?_⟩
    choose c hc using h
    refine ⟨⟨c, fun N => ?_⟩, Subtype.ext (funext hc)⟩
    have h1 := f.2 (m + N)
    rw [IsLocallyConstant.iff_eventually_eq] at h1 ⊢
    refine fun g => (h1 g).mono fun g' e => ?_
    simp only [Function.comp] at e ⊢
    rw [← sub_eq_zero, ← map_sub, hker] at e ⊢
    obtain ⟨p, hp⟩ := e
    refine ⟨p, sub_eq_zero.1 (htf' m _ ?_)⟩
    rw [smul_sub, smul_sub, hc, hc, smul_smul, ← pow_add, hp, sub_self]
  let R : ∀ m, C →ₗ[A] (G → Pm m) := fun m => ((red m).compLeft G).comp C.subtype
  have hR : ∀ m, LinearMap.ker (R m) = (Ideal.span {t ^ m} • ⊤ : Submodule A C) := fun m => by
    ext f
    rw [mC, LinearMap.mem_ker, funext_iff]
    rfl
  have hS : ∀ m, R m '' ((Ideal.span {t ^ m} • ⊤ : Submodule A (ι → P)).comap (Φ.comp C.subtype) : Submodule A C)
      = Z m := fun m => by
    ext h
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hZ m f.1).2 ⟨f.2 m, (mC' m _).1 hf⟩
    · intro hh
      obtain ⟨s, hs⟩ := (hsurj m).hasRightInverse
      have e : red m ∘ (s ∘ h) = h := funext fun g => hs _
      have h2 := (hZ m (s ∘ h)).1 (by rw [e]; exact hh)
      rw [e] at h2
      exact ⟨⟨s ∘ h, fun N => h2.1.comp (red N ∘ s)⟩, (mC' m _).2 h2.2, e⟩
  have hH : IsHausdorff (Ideal.span {t}) C := ⟨fun f hf => Subtype.ext (funext fun g => hsep _ fun m => by
    have := hf m
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, sub_zero, mC] at this
    exact this g)⟩
  have hH' : IsHausdorff (Ideal.span {t}) (ι → P) := ⟨fun f hf => funext fun g => hsep _ fun m => by
    have := hf m
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, sub_zero, mC'] at this
    exact this g⟩
  have hP : IsPrecomplete (Ideal.span {t}) C := ⟨fun u hu => by
    have h1 : ∀ g, ∃ L, ∀ m, red m ((u m).1 g) = red m L := fun g => hcomp _ fun m n hmn => by
      have := hu hmn
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, mC] at this
      rw [← sub_eq_zero, ← map_sub]
      exact this g
    choose L hL using h1
    refine ⟨⟨L, fun m => ?_⟩, fun m => ?_⟩
    · have : red m ∘ L = red m ∘ (u m).1 := funext fun g => (hL g m).symm
      rw [this]; exact (u m).2 m
    · rw [SModEq.sub_mem, Ideal.span_singleton_pow, mC]
      intro g
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (hL g m))⟩
  obtain ⟨-, e, he⟩ := solCnt A C (ι → P) t (Φ.comp C.subtype) (B.comap C.subtype) ht
    (fun y hy => Subtype.ext (funext fun g => htf _ (congrFun (congrArg Subtype.val hy) g)))
    (fun y hy => funext fun g => htf _ (congrFun hy g)) hA {} hH'
    (by
      obtain ⟨e⟩ := dg_equiv (R 1) _
        ((Ideal.span {t ^ 1} • ⊤ : Submodule A (ι → P)).comap (Φ.comp C.subtype)) (hR 1)
      rw [hS, pow_one] at e
      have := hZ1.to_subtype
      exact Finite.of_equiv _ e.symm)
    (fun b hb => (hB _ hb).1) (fun z hz => hdet z.1 z.2 hz)
  refine ⟨e, fun m => ?_⟩
  obtain ⟨e1⟩ := dg_equiv (R m) _
    ((Ideal.span {t ^ m} • ⊤ : Submodule A (ι → P)).comap (Φ.comp C.subtype)) (hR m)
  obtain ⟨e2⟩ := dg_equiv (R m) _ (B.comap C.subtype) (hR m)
  have h3 := (he m).2
  rw [Nat.card_congr e1, Nat.card_congr e2, hS, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h3
  refine h3.trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard ?_ (hBm m)))
  rintro _ ⟨b, hb, rfl⟩
  exact (hB _ hb).2 m
section red
variable {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n)
private theorem dg_q (m : ℕ) (a b : x.A) :
    Ideal.Quotient.mk (Ideal.span {x.t ^ m}) a = Ideal.Quotient.mk _ b ↔
      ∀ d < m, PowerSeries.coeff d a = PowerSeries.coeff d b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]
private theorem dg_red (g m : ℕ) (a b : DD x.A g) : x.redD g m a = x.redD g m b ↔
    Ideal.Quotient.mk (Ideal.span {x.t ^ m}) a.a = Ideal.Quotient.mk _ b.a ∧
    (∀ j, Ideal.Quotient.mk (Ideal.span {x.t ^ m}) (a.ep j) = Ideal.Quotient.mk _ (b.ep j)) ∧
    (∀ j, Ideal.Quotient.mk (Ideal.span {x.t ^ m}) (a.ep' j) = Ideal.Quotient.mk _ (b.ep' j)) ∧
    Ideal.Quotient.mk (Ideal.span {x.t ^ m}) a.eta = Ideal.Quotient.mk _ b.eta := by
  rw [DD.ext_iff, funext_iff, funext_iff]
  rfl
private theorem dg_qsep {a : x.A}
    (e : ∀ m, Ideal.Quotient.mk (Ideal.span {x.t ^ m}) a = Ideal.Quotient.mk _ 0) : a = 0 :=
  PowerSeries.ext fun d => (dg_q x (d + 1) a 0).1 (e _) d (Nat.lt_succ_self d)
private theorem dg_sep {g : ℕ} {a : DD x.A g} (e : ∀ m, x.redD g m a = 0) : a = 0 := by
  have e' : ∀ m, x.redD g m a = x.redD g m 0 := fun m => by rw [e, map_zero]
  simp only [dg_red] at e'
  ext1
  · exact dg_qsep x fun m => (e' m).1
  · exact funext fun j => dg_qsep x fun m => (e' m).2.1 j
  · exact funext fun j => dg_qsep x fun m => (e' m).2.2.1 j
  · exact dg_qsep x fun m => (e' m).2.2.2
private theorem dg_surj (g m : ℕ) : Function.Surjective (x.redD g m) := by
  rintro ⟨a, ep, ep', eta⟩
  have s := Ideal.Quotient.mk_surjective (I := Ideal.span {x.t ^ m})
  obtain ⟨a, rfl⟩ := s a
  obtain ⟨eta, rfl⟩ := s eta
  choose e he using fun j => s (ep j)
  choose e' he' using fun j => s (ep' j)
  exact ⟨⟨a, e, e', eta⟩, DD.ext rfl (funext he) (funext he') rfl⟩
private theorem dg_ker (g m : ℕ) (a : DD x.A g) : x.redD g m a = 0 ↔ ∃ p, x.t ^ m • p = a := by
  constructor
  · intro e
    rw [← map_zero (x.redD g m), dg_red] at e
    simp only [Ideal.Quotient.eq, Ideal.mem_span_singleton, DD.zero_a, DD.zero_ep, DD.zero_ep', DD.zero_eta,
      sub_zero] at e
    obtain ⟨⟨a', ha⟩, h2, h3, ⟨eta', heta⟩⟩ := e
    choose e he using h2
    choose e' he' using h3
    refine ⟨⟨a', e, e', eta'⟩, ?_⟩
    rw [dg_smul]
    exact DD.ext ha.symm (funext fun j => (he j).symm) (funext fun j => (he' j).symm) heta.symm
  · rintro ⟨p, rfl⟩
    have h0 : algebraMap x.A (x.Am m) (x.t ^ m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [map_smul, dg_smul, h0]
    ext <;> simp
private theorem dg_tf (g : ℕ) (a : DD x.A g) (h : x.t • a = 0) : a = 0 := by
  rw [dg_smul, DD.ext_iff, funext_iff, funext_iff] at h
  simpa [DD.ext_iff, funext_iff] using h
private theorem dg_qcomp (u : ℕ → x.A) (h : ∀ m n, m ≤ n →
    Ideal.Quotient.mk (Ideal.span {x.t ^ m}) (u m) = Ideal.Quotient.mk _ (u n)) :
    ∃ L, ∀ m, Ideal.Quotient.mk (Ideal.span {x.t ^ m}) (u m) = Ideal.Quotient.mk _ L := by
  refine ⟨PowerSeries.mk fun d => PowerSeries.coeff d (u (d + 1)), fun m => (dg_q x _ _ _).2 fun d hd => ?_⟩
  rw [PowerSeries.coeff_mk]
  exact ((dg_q x _ _ _).1 (h (d + 1) m hd) d (Nat.lt_succ_self d)).symm
private theorem dg_comp (g : ℕ) (u : ℕ → DD x.A g) (h : ∀ m n, m ≤ n → x.redD g m (u m) = x.redD g m (u n)) :
    ∃ L, ∀ m, x.redD g m (u m) = x.redD g m L := by
  simp only [dg_red] at h ⊢
  obtain ⟨a, ha⟩ := dg_qcomp x _ fun m n e => (h m n e).1
  choose b hb using fun j => dg_qcomp x _ fun m n e => (h m n e).2.1 j
  choose c hc using fun j => dg_qcomp x _ fun m n e => (h m n e).2.2.1 j
  obtain ⟨d, hd⟩ := dg_qcomp x _ fun m n e => (h m n e).2.2.2
  exact ⟨⟨a, b, c, d⟩, fun m => ⟨ha m, fun j => hb j m, fun j => hc j m, hd m⟩⟩
private theorem dg_lc {Γ R : Type} [TopologicalSpace Γ] {n : ℕ} (f : Γ → Matrix (Fin n) (Fin n) R) :
    IsLocallyConstant f ↔ ∀ i j, IsLocallyConstant fun g => f g i j := by
  refine ⟨fun h i j => h.comp fun Z => Z i j, fun h => ?_⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g0
  have : ∀ᶠ g in nhds g0, ∀ i j, f g i j = f g0 i j :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (h i j).eventually_eq g0
  filter_upwards [this] with g hg
  exact Matrix.ext hg
private theorem dg_cont {Γ : Type} [TopologicalSpace Γ] {g : ℕ} (f : Γ → DD x.A g)
    (h : ∀ m, IsLocallyConstant fun s => x.redD g m (f s)) :
    AdicCont (Ideal.span {algebraMap x.A (DD x.A g) x.t}) f := by
  intro m
  have h1 := h m
  rw [IsLocallyConstant.iff_eventually_eq] at h1 ⊢
  refine fun s => (h1 s).mono fun s' e => ?_
  rw [← sub_eq_zero, ← map_sub, dg_ker] at e
  obtain ⟨p, hp⟩ := e
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_pow, ← hp, Algebra.smul_def]
  exact dvd_mul_right _ _
variable {x} (k : Kap x)
private theorem dg_ρ1 (m : ℕ) (g : F.G₀) : (x.redD k.g m).mapMatrix (k.ρ1 x.A g) = k.ρ1 (x.Am m) g := by
  have a1 : ∀ Z : Fin k.g → Matrix (Fin n) (Fin n) x.A,
      (x.redD k.g m).mapMatrix (DD.epM fun j => (Z j).map (algebraMap x.A x.A)) =
      DD.epM fun j => (Z j).map (algebraMap x.A (x.Am m)) := fun Z => by
    ext a b <;> simp [DD.epM]
  have a2 : ∀ Z : Matrix (Fin n) (Fin n) x.A, (x.redD k.g m).mapMatrix (Z.map (algebraMap x.A (DD x.A k.g))) =
      Z.map (algebraMap x.A (DD (x.Am m) k.g)) := fun Z => by
    ext1 a b
    exact (x.redD k.g m).commutes _
  simp only [Kap.ρ1, NP.ρX, map_mul, map_add, map_one, a1, a2]
private theorem dg_eps (m : ℕ) (g : F.Γ) (Z : Matrix (Fin n) (Fin n) (DD x.A k.g)) :
    (x.redD k.g m).mapMatrix (epsD k x.A g • Z) = epsD k (x.Am m) g • (x.redD k.g m).mapMatrix Z := by
  simp only [epsD, algebraMap_smul, map_smul]
private theorem dgCut_iff {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g : ℕ} (a : ℕ)
    (Z : Matrix (Fin n) (Fin n) (DD X g)) : dgCut a Z = 0 ↔ Z ∈ pairedDualFirstOrderDualMatrixSpace n A X g a := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  by_cases h : ((i : ℕ) < a ↔ (j : ℕ) < a)
  · simp only [dgCut, Matrix.of_apply, if_pos h]
    simp [h, ddPart, DD.ext_iff, funext_iff]
  · simp only [dgCut, Matrix.of_apply, if_neg h]
    simp [h, ddPart, DD.ext_iff, funext_iff]
variable (X : Type) [CommRing X] [Algebra x.A X] {q : ℕ} (sg : Fin q → F.G₀)
private theorem dgPhi_iff (z : F.G₀ → Matrix (Fin n) (Fin n) (DD X k.g)) :
    (∀ i, dgPhi k X sg z i = 0) ↔ (∀ g, z g ∈ pairedDualFirstOrderDualMatrixSpace n x.A X k.g x.a) ∧
      (∀ g h, z (g * h) = z g + epsD k X g • (k.ρ1 X g * z h * k.ρ1 X g⁻¹)) ∧
      (∀ g, z (F.conj g) = -(epsD k X F.c • (z g)ᵀ)) ∧ ∀ j, ell k X (sg j) z = 0 := by
  simp only [Sum.forall, Prod.forall, dgPhi, sub_eq_zero, dgCut_iff (A := x.A)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => ⟨fun h => ?_, fun h => ?_⟩)))
  · have i : Fin n := ⟨0, lt_of_lt_of_le x.a_pos x.a_le⟩
    exact congrArg DD.a (congrFun (congrFun h i) i)
  · rw [h, map_zero]; rfl
private theorem dgPhi_nat (m : ℕ) (z : F.G₀ → Matrix (Fin n) (Fin n) (DD x.A k.g)) (i) :
    (x.redD k.g m).mapMatrix (dgPhi k x.A sg z i) =
      dgPhi k (x.Am m) sg (fun g => (x.redD k.g m).mapMatrix (z g)) i := by
  rcases i with g | p | g | j
  · ext1 a b
    simp only [dgPhi, dgCut, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> ext <;> simp
  · simp only [dgPhi, map_sub, map_add, dg_eps, map_mul, dg_ρ1]
  · simp only [dgPhi, map_sub, map_neg, dg_eps]
    rfl
  · have : ell k (x.Am m) (sg j) (fun g => (x.redD k.g m).mapMatrix (z g)) =
        Ideal.Quotient.mkₐ x.A _ (ell k x.A (sg j) z) := by
      rw [ell, ← dg_ρ1, ← map_mul, AlgHom.mapMatrix_apply, ← AddMonoidHom.map_trace (x.redD k.g m)]
      rfl
    ext1 a b
    simp only [dgPhi]
    rw [this]
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    ext <;> simp
end red
end

set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (q : ℕ) (sg : Fin q → G0.G₀), PhiCond G0.Γ l → (∀ j, sg j ∈ G0.frame.G') → Detects k (Set.range sg) → ∃ C : ℕ, ∀ m, {z | z ∈ TwZ k (x.Am m) ∧ ∀ j, ell k (x.Am m) (sg j) z = 0}.ncard ≤ (TwB k (x.Am m)).ncard * Nat.card x.K ^ C := by
  intro l _ L G0 n x k q sg hΦ hsg hD
  let χ : G0.Γ →* x.A :=
    ((algebraMap ℤ_[l] x.A : ℤ_[l] →+* x.A) : ℤ_[l] →* x.A).comp ((Units.coeHom ℤ_[l]).comp G0.ε)
  have hok : AdOk G0.frame (fun g => k.ρ1 x.A g) (fun g => epsD k x.A g) (pairedDualFirstOrderDualMatrixSpace n x.A x.A k.g x.a) :=
    (ok1 l L G0 G0 (Glob.Hom.refl G0) n x k x.A χ).2.1
  obtain ⟨rep, r1, r2⟩ := adEx l G0.frame _ _ n _ _ _ hok
  have eK : IsLocalRing.ResidueField x.A ≃ x.K := (PowerSeries.residueFieldOfPowerSeries (k := x.K)).toEquiv
  haveI : Finite (IsLocalRing.ResidueField x.A) := Finite.of_equiv _ eK.symm
  rw [← Nat.card_congr eK]
  refine dg_abs x.A _ G0.G₀ _ x.t (fun m => Matrix (Fin n) (Fin n) (DD (x.Am m) k.g))
    (fun m => (x.redD k.g m).mapMatrix.toLinearMap) (dgL k sg) (dgB k)
    (fun m => {z | z ∈ TwZ k (x.Am m) ∧ ∀ j, ell k (x.Am m) (sg j) z = 0}) (fun m => TwB k (x.Am m))
    PowerSeries.X_irreducible inferInstance (fun m Z => ?_) (fun m Z => ?_)
    (fun Z h => Matrix.ext fun i j => dg_tf x _ _ (congrFun (congrFun h i) j))
    (fun Z h => Matrix.ext fun i j => dg_sep x fun m => congrFun (congrFun (h m) i) j) (fun u h => ?_)
    (fun m f => ?_) ((finTw l L G0 n x k 1 hΦ).subset fun z hz => hz.1) (fun m => ?_) ?_ (fun f hf h0 => ?_)
  · choose Y hY using fun i j => dg_surj x k.g m (Z i j)
    exact ⟨Matrix.of Y, Matrix.ext hY⟩
  · constructor
    · intro h
      choose Y hY using fun i j => (dg_ker x k.g m (Z i j)).1 (congrFun (congrFun h i) j)
      exact ⟨Matrix.of Y, Matrix.ext hY⟩
    · rintro ⟨Y, rfl⟩
      exact Matrix.ext fun i j => (dg_ker x k.g m _).2 ⟨Y i j, rfl⟩
  · choose Y hY using fun i j => dg_comp x k.g (fun m => u m i j) fun a b e => congrFun (congrFun (h a b e) i) j
    exact ⟨Matrix.of Y, fun m => Matrix.ext fun i j => hY i j m⟩
  · obtain ⟨-, -, -, -, -, -, ht, -⟩ := finAm l G0.frame n x m k.g
    have e : (∀ i, (x.redD k.g m).mapMatrix (dgPhi k x.A sg f i) = 0) ↔ _ :=
      (forall_congr' fun i => by rw [dgPhi_nat]).trans
        (dgPhi_iff k (x.Am m) sg fun g => (x.redD k.g m).mapMatrix (f g))
    refine ⟨fun ⟨⟨a1, a2, a3, a4⟩, a5⟩ => ⟨(dg_lc _).2 fun i j => (adicLC _ _ _ m _ ht).1 (a2 i j),
      e.2 ⟨a1, a3, a4, a5⟩⟩, fun ⟨a1, a2⟩ => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := e.1 a2
    exact ⟨⟨b1, fun i j => (adicLC _ _ _ m _ ht).2 ((dg_lc _).1 a1 i j), b2, b3⟩, b4⟩
  · haveI := (finAm l G0.frame n x m k.g).2.2.1
    haveI : Finite (Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)) :=
      inferInstanceAs (Finite (Fin n → Fin n → DD (x.Am m) k.g))
    refine (Set.finite_range fun (Y : Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)) (g : G0.frame.G₀) =>
      epsD k (x.Am m) g • (k.ρ1 (x.Am m) g * Y * k.ρ1 (x.Am m) g⁻¹) - Y).subset ?_
    rintro _ ⟨Y, -, -, rfl⟩
    exact ⟨Y, rfl⟩
  · rintro _ ⟨Y, a1, a2, rfl⟩
    refine ⟨funext ((dgPhi_iff k x.A sg _).2 ?_), fun m => ⟨(x.redD k.g m).mapMatrix Y, ?_, ?_, funext fun g => ?_⟩⟩
    · obtain ⟨y, rfl⟩ : ∃ y : pairedDualFirstOrderDualMatrixSpace n x.A x.A k.g x.a, y.1 = Y := ⟨⟨Y, a1⟩, rfl⟩
      have hc : rep G0.c y = y := Subtype.ext ((r2 y).trans a2)
      have hc' : rep G0.c⁻¹ y = y := by
        conv_lhs => rw [← hc, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      have e : ∀ g : G0.frame.G₀, epsD k x.A g • (k.ρ1 x.A g * y.1 * k.ρ1 x.A g⁻¹) - y.1 = (rep g y - y).1 :=
        fun g => by rw [Submodule.coe_sub, r1]
      refine ⟨fun g => by rw [e]; exact Subtype.property _, fun g h => ?_, fun g => ?_, fun j => ?_⟩
      · rw [e, e, e]
        refine Eq.trans ?_ (congrArg _ (r1 g _))
        rw [← Submodule.coe_add, Subgroup.coe_mul, map_mul, map_sub, Module.End.mul_apply, sub_add_sub_cancel']
      · rw [e, e]
        refine Eq.trans ?_ (r2 _)
        have : ((G0.frame.conj g : G0.frame.G₀) : G0.Γ) = G0.c * g * G0.c⁻¹ := rfl
        rw [this, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hc', map_sub, hc]
      · have h1 : G0.ε (sg j) = 1 := hsg j
        have h2 : epsD k x.A (sg j : G0.frame.G₀) = 1 := by
          change algebraMap x.A _ (algebraMap ℤ_[l] x.A (G0.ε (sg j) : ℤ_[l])) = 1
          rw [h1, Units.val_one, map_one, map_one]
        have h3 : k.ρ1 x.A (sg j)⁻¹ * k.ρ1 x.A (sg j) = 1 := by
          rw [← (rho1 l _ n x k x.A).2.1, inv_mul_cancel, (rho1 l _ n x k x.A).1]
        simp only [ell]
        rw [h2, one_smul, Matrix.sub_mul, Matrix.mul_assoc, h3, Matrix.mul_one, Matrix.trace_sub,
          Matrix.trace_mul_comm, sub_self, DD.zero_eta]
    · have := dgPhi_nat k sg m (fun _ => Y) (.inl 1)
      simp only [dgPhi] at this
      rw [(dgCut_iff (A := x.A) _ _).2 a1, map_zero] at this
      exact (dgCut_iff _ _).1 this.symm
    · have := congrArg (x.redD k.g m).mapMatrix a2
      rw [map_neg, dg_eps] at this
      exact this
    · change (x.redD k.g m).mapMatrix (_ - _) = _
      simp only [map_sub, dg_eps, map_mul, dg_ρ1]
  · obtain ⟨b1, b2, b3, b4⟩ := (dgPhi_iff k x.A sg f).1 (congrFun h0)
    refine hD f ⟨b1, fun i j => dg_cont x _ fun m => (dg_lc _).1 (hf m) i j, b2, b3⟩ ?_
    rintro _ ⟨j, rfl⟩
    exact b4 j
end UpperTheory.V.Pa
