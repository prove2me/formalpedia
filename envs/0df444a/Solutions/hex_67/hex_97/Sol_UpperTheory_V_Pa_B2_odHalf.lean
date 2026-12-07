-- Prove2me | solution 1 for UpperTheory.V.Pa.B2.odHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:43.926075+00:00
-- url     : https://prove2.me/submissions/66cf0fbf-91a7-4884-87d1-734055ca8669

import Definitions.hex_b1.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_InV
import Definitions.hex_09.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_TyCard
import Definitions.hex_1d.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_OdHalf
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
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
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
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
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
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
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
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
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_bc.hex_c0.Thm_UpperTheory_V_Pa_tyCard
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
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
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
private theorem swap_count {M : Type} [AddCommGroup M] (s p : M →+ M) (hs : ∀ m, s (s m) = m)
    (hp : ∀ m, p (p m) = p m) (h1 : ∀ u, p u = u → p (s u) = 0) (h2 : ∀ u, p u = 0 → p (s u) = s u) :
    Nat.card M = Nat.card {u // p u = u} ^ 2 ∧ Nat.card {m // s m = m} = Nat.card {u // p u = u} := by
  have ps : ∀ m, s m = m → s (p m) = m - p m := by
    intro m hm
    have hu : p (p m) = p m := hp m
    have hw : p (m - p m) = 0 := by rw [map_sub, hp, sub_self]
    have e1 := h1 _ hu
    have e2 := h2 _ hw
    have e3 : s (m - p m) = p m := by
      rw [← e2, map_sub s, hm, map_sub p, e1, sub_zero]
    rw [map_sub s, hm] at e3
    rw [eq_sub_iff_add_eq, add_comm]
    exact (sub_eq_iff_eq_add.mp e3).symm
  let eM : M ≃ {u // p u = u} × {u // p u = 0} :=
    { toFun := fun m => (⟨p m, hp m⟩, ⟨m - p m, by rw [map_sub, hp, sub_self]⟩)
      invFun := fun q => q.1.1 + q.2.1
      left_inv := fun m => by simp
      right_inv := fun q => by
        obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := q
        ext <;> simp [map_add, hu, hw] }
  let eK : {u // p u = 0} ≃ {u // p u = u} :=
    { toFun := fun w => ⟨s w.1, h2 _ w.2⟩
      invFun := fun u => ⟨s u.1, h1 _ u.2⟩
      left_inv := fun w => Subtype.ext (hs _)
      right_inv := fun u => Subtype.ext (hs _) }
  let eF : {m // s m = m} ≃ {u // p u = 0} :=
    { toFun := fun m => ⟨m.1 - p m.1, by rw [map_sub, hp, sub_self]⟩
      invFun := fun w => ⟨w.1 + s w.1, by rw [map_add, hs, add_comm]⟩
      left_inv := fun m => Subtype.ext (by
        show m.1 - p m.1 + s (m.1 - p m.1) = m.1
        rw [map_sub, m.2, ps _ m.2]
        abel)
      right_inv := fun w => Subtype.ext (by
        show w.1 + s w.1 - p (w.1 + s w.1) = w.1
        rw [map_add, w.2, h2 _ w.2]
        abel) }
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr eM, Nat.card_prod, Nat.card_congr eK, sq]
  · rw [Nat.card_congr eF, Nat.card_congr eK]
private theorem triple_product_entry_zero {X : Type} [CommRing X] {n : ℕ} (P Z Q : Matrix (Fin n) (Fin n) X) (i j : Fin n)
    (h : ∀ k m, P i k = 0 ∨ Z k m = 0 ∨ Q m j = 0) : (P * Z * Q) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases h k m with e | e | e <;> simp [e]
private theorem cut_eq {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {n a : ℕ} (Z : Od A X n a) :
    cut A X n a Z = Z ↔ ∀ i j : Fin n, ¬ (i : ℕ) < a → Z.1 i j = 0 := by
  constructor
  · intro hZ i j hi
    have := congrArg (fun W : Od A X n a => W.1 i j) hZ
    simpa [cut, hi] using this.symm
  · intro hZ
    ext i j
    by_cases hi : (i : ℕ) < a <;> simp [cut, hi, hZ i j]
private theorem cut_zero {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {n a : ℕ} (Z : Od A X n a) :
    cut A X n a Z = 0 ↔ ∀ i j : Fin n, (i : ℕ) < a → Z.1 i j = 0 := by
  constructor
  · intro hZ i j hi
    have := congrArg (fun W : Od A X n a => W.1 i j) hZ
    simpa [cut, hi] using this
  · intro hZ
    ext i j
    by_cases hi : (i : ℕ) < a <;> simp [cut, hi, hZ i j]
private theorem cut_card (A X : Type) [CommRing A] [CommRing X] [Algebra A X] {n a : ℕ} (ha : a ≤ n) :
    Nat.card {u // cut A X n a u = u} = Nat.card X ^ (a * (n - a)) := by
  classical
  let e : {u // cut A X n a u = u} ≃ ({i : Fin n // (i : ℕ) < a} × {j : Fin n // ¬ (j : ℕ) < a} → X) :=
    { toFun := fun u p => u.1.1 p.1.1 p.2.1
      invFun := fun f => ⟨⟨Matrix.of fun i j =>
          if h : (i : ℕ) < a ∧ ¬ (j : ℕ) < a then f (⟨i, h.1⟩, ⟨j, h.2⟩) else 0,
          (mem_od _).2 (fun i j hij => by
            rw [Matrix.of_apply, dif_neg]
            rintro ⟨h1, h2⟩
            exact h2 (hij.1 h1))⟩,
        (cut_eq _).2 (fun i j hi => by simp [hi])⟩
      left_inv := fun u => by
        apply Subtype.ext
        apply Subtype.ext
        ext i j
        simp only [Matrix.of_apply]
        split_ifs with h
        · rfl
        · by_cases hi : (i : ℕ) < a
          · have hj : (j : ℕ) < a := by
              by_contra hj
              exact h ⟨hi, hj⟩
            exact ((mem_od _).1 u.1.2 i j (iff_of_true hi hj)).symm
          · exact ((cut_eq _).1 u.2 i j hi).symm
      right_inv := fun f => by
        funext p
        simp [p.1.2, p.2.2] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_prod,
    Nat.card_eq_fintype_card (α := {i : Fin n // (i : ℕ) < a}),
    Nat.card_eq_fintype_card (α := {j : Fin n // ¬ (j : ℕ) < a}), Fintype.card_fin_lt_of_le ha,
    Fintype.card_subtype_compl, Fintype.card_fin_lt_of_le ha, Fintype.card_fin]
private theorem od_swap {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {n a : ℕ} (ha : a ≤ n)
    (s : Od A X n a →+ Od A X n a) (hs : ∀ m, s (s m) = m) (P Q : Matrix (Fin n) (Fin n) X)
    (hP : ∀ i j : Fin n, ¬ (((i : ℕ) < a) ↔ ((j : ℕ) < a)) → P i j = 0)
    (e : ∀ m, (s m).1 = P * (-(m.1)ᵀ) * Q) :
    Nat.card (Od A X n a) = (Nat.card X ^ (a * (n - a))) ^ 2 ∧
      Nat.card {m // s m = m} = Nat.card X ^ (a * (n - a)) := by
  have hu : ∀ (u : Od A X n a) (i j : Fin n), ((i : ℕ) < a ↔ (j : ℕ) < a) → u.1 i j = 0 :=
    fun u => (mem_od _).1 u.2
  have hp : ∀ m, cut A X n a (cut A X n a m) = cut A X n a m := by
    intro m
    rw [cut_eq]
    intro i j hi
    simp [cut, hi]
  have h1 : ∀ u, cut A X n a u = u → cut A X n a (s u) = 0 := by
    intro u hc
    rw [cut_eq] at hc
    rw [cut_zero]
    intro i j hi
    rw [e]
    apply triple_product_entry_zero
    intro k m
    by_cases hk : (k : ℕ) < a
    · right; left
      by_cases hm : (m : ℕ) < a
      · simp [hu u m k (iff_of_true hm hk)]
      · simp [hc m k hm]
    · left
      exact hP i k (fun hh => hk (hh.1 hi))
  have h2 : ∀ u, cut A X n a u = 0 → cut A X n a (s u) = s u := by
    intro u hc
    rw [cut_zero] at hc
    rw [cut_eq]
    intro i j hi
    rw [e]
    apply triple_product_entry_zero
    intro k m
    by_cases hk : (k : ℕ) < a
    · left
      exact hP i k (fun hh => hi (hh.2 hk))
    · right; left
      by_cases hm : (m : ℕ) < a
      · simp [hc m k hm]
      · simp [hu u m k (iff_of_false hm hk)]
  obtain ⟨c1, c2⟩ := swap_count s (cut A X n a) hs hp h1 h2
  rw [cut_card A X ha] at c1 c2
  exact ⟨c1, c2⟩
private theorem card_of_ker {A M Q Q' : Type} [CommRing A] [AddCommGroup M] [AddCommGroup Q] [AddCommGroup Q']
    [Module A M] [Module A Q] [Module A Q'] (f : M →ₗ[A] Q) (g : M →ₗ[A] Q') (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ∀ m, f m = 0 ↔ g m = 0) : Nat.card Q = Nat.card Q' := by
  have hk : LinearMap.ker f = LinearMap.ker g := by
    ext m
    simp [h m]
  exact Nat.card_congr (((f.quotKerEquivOfSurjective hf).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans (g.quotKerEquivOfSurjective hg)).toEquiv
private theorem w_wi {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n) (X : Type) [CommRing X]
    [Algebra x.A X] (v : F.Vl) : x.wiX X v * x.wX X v = 1 := by
  simp only [NP.wiX, NP.wX]
  rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
end

set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2
namespace UpperTheory.V.Pa.B2
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (X : Type) [CommRing X] [Algebra x.A X] [Finite X] (D : Dat x.A (plOf G)), l ≠ 2 → IsOd h x X D → Nat.card D.M.X = (Nat.card X ^ (x.a * (n - x.a))) ^ 2 ∧ (∀ γ : G.Γ, G.η γ = -1 → γ * γ = 1 → Nat.card {m : D.M.X // D.M.ρ γ m = m} = Nat.card X ^ (x.a * (n - x.a))) ∧ ∀ v, Nat.card (D.Q (inV G v)).X = Nat.card X ^ (x.a * (n - x.a)) := by
  intro l _ L G G0 h n x X _ _ _ D hl hO
  classical
  have hPd : ∀ g0 : G.G₀, ∀ i j : Fin n, ¬((i : ℕ) < x.a ↔ (j : ℕ) < x.a) → x.ρX X (h.p₀ g0) i j = 0 := by
    intro g0 i j hij
    have hb : ∀ i j : Fin n, (((i : ℕ) < x.a ↔ (j : ℕ) < x.a) → (mat x.ρ) (h.p₀ g0) i j ∈ (⊤ : Submodule x.A x.A)) ∧
        (¬((i : ℕ) < x.a ↔ (j : ℕ) < x.a) → (mat x.ρ) (h.p₀ g0) i j ∈ (⊥ : Submodule x.A x.A)) :=
      x.blk _
    have h0 := (Submodule.mem_bot _).1 ((hb i j).2 hij)
    simp [NP.ρX, h0]
  have main : ∀ γ : G.Γ, G.η γ = -1 → γ * γ = 1 →
      Nat.card (Od x.A X n x.a) = (Nat.card X ^ (x.a * (n - x.a))) ^ 2 ∧
      Nat.card {m : D.M.X // D.M.ρ γ m = m} = Nat.card X ^ (x.a * (n - x.a)) := by
    intro γ hη hγ
    have hmem : γ * G.c ∈ G.η.ker := by
      rw [MonoidHom.mem_ker, map_mul, hη, G.η_c]
      rfl
    have hγ' : γ = ((⟨γ * G.c, hmem⟩ : G.G₀) : G.Γ) * G.c := by
      show γ = γ * G.c * G.c
      rw [mul_assoc, G.c_sq, mul_one]
    let s : Od x.A X n x.a →+ Od x.A X n x.a :=
      (hO.e.toLinearMap.comp ((D.M.ρ γ).comp hO.e.symm.toLinearMap)).toAddMonoidHom
    have hs_apply : ∀ m, s m = hO.e (D.M.ρ γ (hO.e.symm m)) := fun m => rfl
    have hs : ∀ m, s (s m) = m := by
      intro m
      rw [hs_apply, hs_apply, LinearEquiv.symm_apply_apply, ← Module.End.mul_apply, ← map_mul, hγ, map_one,
        Module.End.one_apply, LinearEquiv.apply_symm_apply]
    have he : ∀ m, (s m).1 = x.ρX X (h.p₀ ⟨γ * G.c, hmem⟩) * (-(m.1)ᵀ) * x.ρX X (h.p₀ (⟨γ * G.c, hmem⟩ : G.G₀)⁻¹) := by
      intro m
      rw [hs_apply]
      have hsplit : D.M.ρ γ (hO.e.symm m) =
          D.M.ρ ((⟨γ * G.c, hmem⟩ : G.G₀) : G.Γ) (D.M.ρ G.c (hO.e.symm m)) := by
        conv_lhs => rw [hγ']
        rw [map_mul, Module.End.mul_apply]
      rw [hsplit, hO.act, hO.actc, LinearEquiv.apply_symm_apply]
    obtain ⟨c1, c2⟩ := od_swap x.a_le s hs _ _ (hPd ⟨γ * G.c, hmem⟩) he
    refine ⟨c1, ?_⟩
    rw [← c2]
    exact Nat.card_congr (hO.e.toEquiv.subtypeEquiv (fun m => by
      show D.M.ρ γ m = m ↔ s (hO.e m) = hO.e m
      rw [hs_apply, LinearEquiv.symm_apply_apply]
      exact ⟨fun hm => by rw [hm], fun hm => hO.e.injective hm⟩))
  obtain ⟨c1, -⟩ := main G.c G.η_c G.c_sq
  refine ⟨?_, fun γ hη hγ => (main γ hη hγ).2, fun v => ?_⟩
  · rw [Nat.card_congr hO.e.toEquiv, c1]
  obtain ⟨-, -, hcard, hwi⟩ := tyCard l G0.frame n x v 0
  have hwi0 : ∀ i k : Fin n, x.ty v i ≠ decide ((k : ℕ) < x.a) → x.wiX X v i k = 0 := by
    intro i k hik
    simp only [NP.wiX, Matrix.map_apply, hwi i k hik, map_zero]
  have hw0 : ∀ k j : Fin n, decide ((k : ℕ) < x.a) ≠ x.ty v j → x.wX X v k j = 0 := by
    intro k j hkj
    simp only [NP.wX, Matrix.map_apply, x.w_blk v k j hkj, map_zero]
  have hY : ∀ (Z : Od x.A X n x.a) (i j : Fin n), x.ty v i = x.ty v j →
      (x.wiX X v * Z.1 * x.wX X v) i j = 0 := by
    intro Z i j hij
    apply triple_product_entry_zero
    intro k m
    by_cases hk : x.ty v i = decide ((k : ℕ) < x.a)
    · by_cases hm : decide ((m : ℕ) < x.a) = x.ty v j
      · right; left
        apply (mem_od _).1 Z.2
        rw [← decide_eq_decide, ← hk, hij, ← hm]
      · right; right
        exact hw0 m j hm
    · left
      exact hwi0 i k hk
  let S := {p : Fin n × Fin n // p.1 < p.2 ∧ x.ty v p.1 ≠ x.ty v p.2}
  let gmap : D.M.X →ₗ[x.A] (S → X) :=
    { toFun := fun m p => (x.wiX X v * (hO.e m).1 * x.wX X v) p.1.2 p.1.1
      map_add' := fun m m' => by
        funext p
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c m => by
        funext p
        simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hsurj : Function.Surjective gmap := by
    intro t
    let Y : Matrix (Fin n) (Fin n) X := Matrix.of fun i j =>
      if hh : j < i ∧ x.ty v j ≠ x.ty v i then t ⟨(j, i), hh⟩ else 0
    have hZ : x.wX X v * Y * x.wiX X v ∈ Od x.A X n x.a := by
      rw [mem_od]
      intro k m hkm
      apply triple_product_entry_zero
      intro i j
      by_cases h1 : decide ((k : ℕ) < x.a) = x.ty v i
      · by_cases h2 : x.ty v j = decide ((m : ℕ) < x.a)
        · right; left
          have hij : x.ty v i = x.ty v j := by rw [← h1, h2, decide_eq_decide.mpr hkm]
          show (if hh : j < i ∧ x.ty v j ≠ x.ty v i then t ⟨(j, i), hh⟩ else 0) = 0
          rw [dif_neg]
          exact fun hh => hh.2 hij.symm
        · right; right
          exact hwi0 j m h2
      · left
        exact hw0 k i h1
    refine ⟨hO.e.symm ⟨_, hZ⟩, ?_⟩
    funext p
    show (x.wiX X v * (hO.e (hO.e.symm ⟨_, hZ⟩)).1 * x.wX X v) p.1.2 p.1.1 = t p
    rw [LinearEquiv.apply_symm_apply]
    show (x.wiX X v * (x.wX X v * Y * x.wiX X v) * x.wX X v) p.1.2 p.1.1 = t p
    rw [show x.wiX X v * (x.wX X v * Y * x.wiX X v) * x.wX X v =
        (x.wiX X v * x.wX X v) * Y * (x.wiX X v * x.wX X v) by simp only [Matrix.mul_assoc],
      w_wi, Matrix.one_mul, Matrix.mul_one]
    show (if hh : p.1.1 < p.1.2 ∧ x.ty v p.1.1 ≠ x.ty v p.1.2 then t ⟨(p.1.1, p.1.2), hh⟩ else 0) = t p
    rw [dif_pos p.2]
  have hker : ∀ m, D.π (inV G v) m = 0 ↔ gmap m = 0 := by
    intro m
    refine (hO.kerV v m).trans ?_
    constructor
    · intro hm
      funext p
      exact hm _ _ p.2.1
    · intro hm i j hji
      by_cases ht : x.ty v j = x.ty v i
      · exact hY _ i j ht.symm
      · exact congrFun hm ⟨(j, i), hji, ht⟩
  rw [card_of_ker (D.π (inV G v)) gmap (D.surj _) hsurj hker, Nat.card_fun]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert hcard
end UpperTheory.V.Pa.B2
