-- Prove2me | solution 1 for UpperTheory.piFamilyProdHom_bijective_characterization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:10.854745+00:00
-- url     : https://prove2.me/submissions/c9e9ffbc-b599-4c0c-a818-60abc8bec8bf

import Definitions.hex_53.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsotypicSeparatesAndEmbedsIntoInvariantSubspace
import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_2a.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PiFamilyProdHomBijectiveCharacterization
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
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
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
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
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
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
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_51.hex_bf.Thm_UpperTheory_isotypic_separates_and_embeds_into_invariant_subspace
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.CuspRep GlobalTheory.WeilDeligne UpperTheory.V.Hi
open UpperTheory.V.W (Plc)
namespace UpperTheory.V.ProductGroupInvariantVectors
private theorem prodHom_apply {R S : Type} [CommRing R] [Fintype S] [DecidableEq S] {H : S → Type}
    [∀ u, Group (H u)] {m : S → ℕ} (c : ∀ u, H u →* Matrix (Fin (m u)) (Fin (m u)) R)
    (k : ∀ u, H u) (i a : ∀ u, Fin (m u)) : prodHom c k i a = ∏ u, c u (k u) (i u) (a u) := rfl
private theorem sum_single {S : Type} [Fintype S] [DecidableEq S] {H : S → Type}
    [∀ u, Group (H u)] {m : S → ℕ} (c : ∀ u, H u →* Matrix (Fin (m u)) (Fin (m u)) ℂ)
    {M : Type} [AddCommGroup M] [Module ℂ M] (f : (∀ u, Fin (m u)) → M) (u : S) (k : H u)
    (i : ∀ u, Fin (m u)) :
    ∑ a, prodHom c (Pi.mulSingle u k) i a • f a = ∑ b, c u k (i u) b • f (Function.update i u b) := by
  symm
  refine Finset.sum_of_injOn (fun b => Function.update i u b) ?_ ?_ ?_ ?_
  · intro b _ b' _ h
    exact Function.update_injective i u h
  · intro b _; simp
  · intro a _ ha
    have : ∃ v, v ≠ u ∧ i v ≠ a v := by
      by_contra hc
      apply ha
      refine ⟨a u, by simp, ?_⟩
      funext v
      by_cases hv : v = u
      · subst hv; simp
      · simp only [Function.update_of_ne hv]
        by_contra h2
        exact hc ⟨v, hv, h2⟩
    obtain ⟨v, hv, hne⟩ := this
    rw [prodHom_apply, Finset.prod_eq_zero (Finset.mem_univ v), zero_smul]
    rw [Pi.mulSingle_eq_of_ne hv, map_one, Matrix.one_apply_ne hne]
  · intro b _
    rw [prodHom_apply, Finset.prod_eq_single u]
    · simp
    · intro v _ hv
      rw [Pi.mulSingle_eq_of_ne hv, map_one, Function.update_of_ne hv, Matrix.one_apply_eq]
    · simp
private theorem inv_iff {S : Type} [Fintype S] [DecidableEq S] {H : S → Type}
    [∀ u, Group (H u)] {m : S → ℕ} (c : ∀ u, H u →* Matrix (Fin (m u)) (Fin (m u)) ℂ)
    {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (∀ u, H u) M)
    (F : (∀ u, Fin (m u)) → M) :
    (∀ k i, ∑ a, prodHom c k i a • ρ k (F a) = F i) ↔
      ∀ u (k : H u) i, ∑ b, c u k (i u) b • ρ (Pi.mulSingle u k) (F (Function.update i u b)) = F i := by
  constructor
  · intro h u k i
    rw [← h (Pi.mulSingle u k) i, sum_single c (fun a => ρ (Pi.mulSingle u k) (F a))]
  · intro h
    let A : (∀ u, H u) → ((∀ u, Fin (m u)) → M) → ((∀ u, Fin (m u)) → M) :=
      fun k F i => ∑ a, prodHom c k i a • ρ k (F a)
    have hmul : ∀ k k' F, A (k * k') F = A k (A k' F) := by
      intro k k' F
      funext i
      simp only [A, map_mul, Matrix.mul_apply, Module.End.mul_apply, map_sum, map_smul,
        Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    have hone : ∀ F, A 1 F = F := by
      intro F
      funext i
      simp [A, Matrix.one_apply]
    let W : Subgroup (∀ u, H u) :=
      { carrier := {k | A k F = F}
        mul_mem' := by
          intro k k' hk hk'
          change A (k * k') F = F
          change A k F = F at hk
          change A k' F = F at hk'
          rw [hmul, hk', hk]
        one_mem' := hone F
        inv_mem' := by
          intro k hk
          change A k⁻¹ F = F
          change A k F = F at hk
          conv_lhs => rw [← hk]
          rw [← hmul, inv_mul_cancel, hone] }
    intro k i
    have hk : k ∈ W := by
      refine Subgroup.pi_mem_of_mulSingle_mem k fun u => ?_
      change A _ F = F
      funext i
      simp only [A]
      rw [sum_single c (fun a => ρ (Pi.mulSingle u (k u)) (F a))]
      exact h u (k u) i
    exact congrFun hk i
private theorem main {S : Type} [Fintype S] [DecidableEq S] {G : S → Type} [∀ u, Group (G u)]
    [∀ u, TopologicalSpace (G u)] [∀ u, IsTopologicalGroup (G u)] (K : ∀ u, Subgroup (G u)) {m : S → ℕ}
    (c : ∀ u, K u → Fin (m u) → Fin (m u) → ℂ)
    {M : Type} [AddCommGroup M] [Module ℂ M] [Nontrivial M] (ρ : Representation ℂ (∀ u, G u) M)
    (σ : ∀ u, SmIrr (G u)) (hσ : ∀ u, IsoSum (ρ.comp (MonoidHom.mulSingle G u)) ⊤ (σ u)) :
    (∃ F : (∀ u, Fin (m u)) → M, F ≠ 0 ∧ ∀ u (k : K u) i,
      ∑ b, c u k (i u) b • ρ (Pi.mulSingle u (k : G u)) (F (Function.update i u b)) = F i) ↔
    ∀ u, ∃ y : Fin (m u) → (σ u).V, y ≠ 0 ∧ ∀ (k : K u) i, ∑ a, c u k i a • (σ u).ρ k (y a) = y i := by
  constructor
  · rintro ⟨F, hF, h⟩ u
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hF
    obtain ⟨p, hp, hp0⟩ := (UpperTheory.isotypic_separates_and_embeds_into_invariant_subspace (G u) M _ (σ u) (hσ u)).1 (F i0) hi0
    refine ⟨fun a => p (F (Function.update i0 u a)), ?_, ?_⟩
    · intro h0
      apply hp0
      simpa using congrFun h0 (i0 u)
    · intro k b
      have h1 := congrArg p (h u k (Function.update i0 u b))
      simp only [Function.update_self, Function.update_idem, map_sum, map_smul] at h1
      beta_reduce
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hp]; rfl
  · intro hy
    choose y hy0 hy using hy
    suffices hT : ∀ T : Finset S, ∃ F : (∀ u, Fin (m u)) → M, F ≠ 0 ∧ ∀ u ∈ T, ∀ (k : K u) i,
        ∑ b, c u k (i u) b • ρ (Pi.mulSingle u (k : G u)) (F (Function.update i u b)) = F i by
      obtain ⟨F, hF, h⟩ := hT Finset.univ
      exact ⟨F, hF, fun u => h u (Finset.mem_univ u)⟩
    choose b0 hb0 using fun u => Function.ne_iff.1 (hy0 u)
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := exists_ne (0 : M)
      exact ⟨fun _ => x, fun h => hx (congrFun h b0), by simp⟩
    | insert u T hu ih =>
      let Y : Submodule ℂ ((∀ u, Fin (m u)) → M) :=
        { carrier := {F | ∀ u ∈ T, ∀ (k : K u) i,
            ∑ b, c u k (i u) b • ρ (Pi.mulSingle u (k : G u)) (F (Function.update i u b)) = F i}
          add_mem' := by
            intro F F' hF hF' v hv k i
            simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
            rw [hF v hv k i, hF' v hv k i]
          zero_mem' := by intro v hv k i; simp
          smul_mem' := by
            intro r F hF v hv k i
            simp only [Pi.smul_apply, map_smul]
            rw [← hF v hv k i, Finset.smul_sum]
            exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _ }
      have hY : Y ≠ ⊥ := by
        obtain ⟨F, hF, h⟩ := ih
        exact (Submodule.ne_bot_iff Y).2 ⟨F, h, hF⟩
      obtain ⟨s, hs, hsY, hsρ⟩ := (UpperTheory.isotypic_separates_and_embeds_into_invariant_subspace (G u) M _ (σ u) (hσ u)).2 _ Y hY (by
        intro g F hF v hv k i
        have hne : v ≠ u := fun h => hu (h ▸ hv)
        change ∑ b, c v k (i v) b • ρ (Pi.mulSingle v (k : G v))
          (ρ (Pi.mulSingle u g) (F (Function.update i v b))) = ρ (Pi.mulSingle u g) (F i)
        rw [← hF v hv k i, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
          (Pi.mulSingle_commute (Ne.symm hne) g (k : G v)).eq])
      have h0 : s (y u (b0 u)) ≠ 0 := fun h => hb0 u (hs (by rw [h]; simp))
      obtain ⟨i0, hi0⟩ := Function.ne_iff.1 h0
      refine ⟨fun i => s (y u (i u)) (Function.update i u (i0 u)), ?_, ?_⟩
      · intro h
        apply hi0
        simpa using congrFun h (Function.update i0 u (b0 u))
      · intro v hv k i
        rcases Finset.mem_insert.1 hv with rfl | hv
        · simp only [Function.update_self, Function.update_idem]
          rw [← hy v k (i v), map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_smul, Pi.smul_apply, hsρ]; rfl
        · have hne : v ≠ u := fun h => hu (h ▸ hv)
          have h1 := hsY (y u (i u)) v hv k (Function.update i u (i0 u))
          simp only [Function.update_of_ne hne] at h1
          beta_reduce
          rw [← h1]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Function.update_of_ne hne.symm, Function.update_comm hne]
end UpperTheory.V.ProductGroupInvariantVectors
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.CuspRep GlobalTheory.WeilDeligne UpperTheory.V.Hi
open UpperTheory.V.W (Plc)
open UpperTheory.V.ProductGroupInvariantVectors
namespace UpperTheory
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] (j : O →+* ℂ) (S : Type) [Fintype S] [DecidableEq S] (G : S → Type) [∀ u, Group (G u)] [∀ u, TopologicalSpace (G u)] [∀ u, IsTopologicalGroup (G u)] (K : ∀ u, Subgroup (G u)) (m : S → ℕ) (τ : ∀ u, K u →* GL (Fin (m u)) O), ∃ (m' : ℕ) (τ' : Subgroup.pi Set.univ K →* GL (Fin m') O), (∀ k : Subgroup.pi Set.univ K, (∀ u, τ u ⟨k.1 u, k.2 u trivial⟩ = 1) → τ' k = 1) ∧ ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Nontrivial M] (ρ : Representation ℂ (∀ u, G u) M) (σ : ∀ u, SmIrr (G u)), (∀ u, IsoSum (ρ.comp (MonoidHom.mulSingle G u)) ⊤ (σ u)) → ((∃ F : Fin m' → M, F ≠ 0 ∧ ∀ (k : Subgroup.pi Set.univ K) i, ∑ a, j (τ' k i a) • ρ k (F a) = F i) ↔ ∀ u, ∃ y : Fin (m u) → (σ u).V, y ≠ 0 ∧ ∀ (k : K u) i, ∑ a, j (τ u k i a) • (σ u).ρ k (y a) = y i) := by
  intro O _ j S _ _ G _ _ _ K m τ
  let e := Fintype.equivFin (∀ u, Fin (m u))
  let r : Subgroup.pi Set.univ K →* (∀ u, K u) :=
    { toFun := fun k u => ⟨k.1 u, k.2 u trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let t : ∀ u, K u →* Matrix (Fin (m u)) (Fin (m u)) O := fun u => (Units.coeHom _).comp (τ u)
  let c : ∀ u, K u →* Matrix (Fin (m u)) (Fin (m u)) ℂ := fun u => (j.mapMatrix.toMonoidHom).comp (t u)
  let Q : Subgroup.pi Set.univ K →* Matrix (Fin _) (Fin _) O :=
    ((Matrix.reindexAlgEquiv O O e).toMulEquiv.toMonoidHom).comp ((prodHom t).comp r)
  have hQ : ∀ k i a, Q k i a = ∏ u, t u (r k u) (e.symm i u) (e.symm a u) := fun _ _ _ => rfl
  refine ⟨_, Q.toHomUnits, ?_, ?_⟩
  · intro k hk
    apply Units.ext
    change Q k = 1
    rw [← map_one Q]
    ext i a
    rw [hQ, hQ]
    refine Finset.prod_congr rfl fun u _ => ?_
    have : t u (r k u) = t u (r 1 u) := by
      rw [map_one, Pi.one_apply, map_one]
      exact congrArg Units.val (hk u)
    rw [this]
  · intro M _ _ _ ρ σ hσ
    let ι : (∀ u, K u) →* (∀ u, G u) :=
      { toFun := fun k u => k u
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hι : ∀ u (k : K u), ι (Pi.mulSingle u k) = Pi.mulSingle u (k : G u) := by
      intro u k
      funext v
      change ((Pi.mulSingle u k : ∀ u, K u) v : G v) = _
      by_cases hv : v = u
      · subst hv; simp
      · simp [Pi.mulSingle_eq_of_ne hv]
    have hj : ∀ k i a, j (Q.toHomUnits k i a) = prodHom c (r k) (e.symm i) (e.symm a) := by
      intro k i a
      change j (Q k i a) = _
      rw [hQ, map_prod]; rfl
    refine Iff.trans ?_ (main K (fun u k i a => c u k i a) ρ σ hσ)
    have key := fun F => inv_iff c (ρ.comp ι) F
    simp only [MonoidHom.comp_apply, hι] at key
    simp only [← key, hj]
    constructor
    · rintro ⟨F, hF, h⟩
      refine ⟨fun i => F (e i), fun h0 => hF ?_, fun k i => ?_⟩
      · funext i
        simpa using congrFun h0 (e.symm i)
      · have h1 := h ⟨ι k, fun u _ => (k u).2⟩ (e i)
        beta_reduce
        rw [← h1, ← e.sum_comp]
        simp only [Equiv.symm_apply_apply]
        rfl
    · rintro ⟨F, hF, h⟩
      refine ⟨fun i => F (e.symm i), fun h0 => hF ?_, fun k i => ?_⟩
      · funext i
        simpa using congrFun h0 (e i)
      · beta_reduce
        rw [← h (r k) (e.symm i), ← e.symm.sum_comp]
        rfl
end UpperTheory
