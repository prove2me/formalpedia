-- Prove2me | solution 1 for UpperTheory.V.Loc.laUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:45:55.192718+00:00
-- url     : https://prove2.me/submissions/45ecefe0-35b6-42f1-b425-691dc06701c4

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_47.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaSpec
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_c9.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HeckeLAdicParameterAbove_3b4df0594ed887d0
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_01.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaUnique
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_f2.hex_31.Thm_Formalism_HC_D7_ord_eq
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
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
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff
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
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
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
attribute [local simp] Formalism.IndefR.NX.coe_sqrtO
attribute [local simp] Formalism.IndefR.NX.mulC_ofAdd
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
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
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
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
private theorem finite_emb {F : Type} [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (w : Plc F) :
    Finite (Emb l w) := by
  classical
  let φ : Emb l w → (F →+* Qbar l) := fun j =>
    (j.1).comp (algebraMap F (HeightOneSpectrum.adicCompletion F w))
  refine Finite.of_injective φ ?_
  intro i j hij
  apply Subtype.ext
  have hd := HeightOneSpectrum.denseRange_algebraMap (K := F) w
  have hfun : (i.1 : HeightOneSpectrum.adicCompletion F w → Qbar l) = j.1 :=
    hd.equalizer i.2 j.2 (funext fun x => DFunLike.congr_fun hij x)
  exact DFunLike.coe_injective hfun
private theorem lin_term {ι L : Type} [Fintype ι] [Field L] [CharZero L] (c : ι → L) (p q : ι → ℕ)
    (H : ∀ n : ℕ, ∏ i, (1 + c i * n) ^ p i = ∏ i, (1 + c i * n) ^ q i) :
    ∑ i, (p i : L) * c i = ∑ i, (q i : L) * c i := by
  classical
  open Polynomial in
  have hmul : ∀ f g : L[X], (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
    intro f g
    rw [coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [add_comm]
  have hlin : ∀ (a : L) (m : ℕ), ((1 + C a * X) ^ m).coeff 0 = 1 ∧ ((1 + C a * X) ^ m).coeff 1 = (m : L) * a := by
    intro a m
    induction m with
    | zero => simp [coeff_one]
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ, mul_coeff_zero, ih.1]
        simp
      · rw [pow_succ, hmul, ih.1, ih.2]
        simp [coeff_one, coeff_C_mul_X]
        push_cast
        ring
  have hprod : ∀ (m : ι → ℕ) (s : Finset ι), (∏ i ∈ s, (1 + C (c i) * X) ^ m i).coeff 0 = 1 ∧
      (∏ i ∈ s, (1 + C (c i) * X) ^ m i).coeff 1 = ∑ i ∈ s, (m i : L) * c i := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simp [coeff_one]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      refine ⟨?_, ?_⟩
      · rw [mul_coeff_zero, ih.1, (hlin (c j) (m j)).1, one_mul]
      · rw [hmul, ih.1, ih.2, (hlin (c j) (m j)).1, (hlin (c j) (m j)).2]
        ring
  have heq : (∏ i, (1 + C (c i) * X) ^ p i) = ∏ i, (1 + C (c i) * X) ^ q i := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : L)))
    · rintro _ ⟨n, rfl⟩
      simp only [Set.mem_setOf_eq, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
      exact H n
    · exact Set.infinite_range_of_injective Nat.cast_injective
  have h1 := congrArg (fun P : L[X] => P.coeff 1) heq
  rw [(hprod p Finset.univ).2, (hprod q Finset.univ).2] at h1
  exact h1
private theorem indep {ι k L Γ : Type} [Fintype ι] [Field k] [Field L] [CharZero L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) (π : k) (h0 : π ≠ 0) (h1 : v π < 1)
    (τ : ι → k →+* L) (hτ : Function.Injective τ) (e : ι → ℤ)
    (H : ∀ u : k, v u = 1 → ∏ i, τ i u ^ e i = 1) : e = 0 := by
  classical
  have hnat : ∀ n : ℕ, v (n : k) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact le_trans (v.map_add _ _) (max_le ih (by simp))
  have hS : ∀ y : k, v y < 1 → ∑ i, (e i : L) * τ i y = 0 := by
    intro y hy
    have key : ∀ n : ℕ, ∏ i, (1 + τ i y * n) ^ (e i).toNat = ∏ i, (1 + τ i y * n) ^ (-e i).toNat := by
      intro n
      have hlt : v ((n : k) * y) < 1 := by
        rw [v.map_mul]
        calc v (n : k) * v y ≤ 1 * v y := by gcongr; exact hnat n
          _ = v y := one_mul _
          _ < 1 := hy
      have hu : v (1 + (n : k) * y) = 1 := v.map_one_add_of_lt hlt
      have hu0 : (1 + (n : k) * y) ≠ 0 := by
        intro h0
        rw [h0, v.map_zero] at hu
        exact zero_ne_one hu
      have hx : ∀ i, τ i (1 + (n : k) * y) = 1 + τ i y * n := by
        intro i
        simp [map_add, map_mul, map_natCast, mul_comm]
      have hne : ∀ i, τ i (1 + (n : k) * y) ≠ 0 := fun i => (map_ne_zero (τ i)).2 hu0
      have h := H _ hu
      have hsplit : ∀ i, τ i (1 + (n : k) * y) ^ e i =
          τ i (1 + (n : k) * y) ^ (e i).toNat / τ i (1 + (n : k) * y) ^ (-e i).toNat := by
        intro i
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hne i), Int.toNat_sub_toNat_neg]
      simp only [hsplit] at h
      rw [Finset.prod_div_distrib, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i))] at h
      simpa only [hx] using h
    have h2 := lin_term (fun i => τ i y) (fun i => (e i).toNat) (fun i => (-e i).toNat) key
    have hcast : ∀ i, (e i : L) = ((e i).toNat : L) - ((-e i).toNat : L) := by
      intro i
      have := congrArg (fun z : ℤ => (z : L)) (Int.toNat_sub_toNat_neg (e i))
      push_cast at this
      exact this.symm
    simp only [hcast, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h2
  let R := v.integer
  let ρ : ι → (R →* L) := fun i => (τ i).toMonoidHom.comp R.subtype.toMonoidHom
  have hinj : Function.Injective ρ := by
    intro i j hij
    apply hτ
    ext x
    rcases le_or_gt (v x) 1 with hx | hx
    · have := DFunLike.congr_fun hij ⟨x, hx⟩
      simpa [ρ] using this
    · have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
      have hxi : v x⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact (inv_lt_one_of_one_lt₀ hx).le
      have := DFunLike.congr_fun hij ⟨x⁻¹, hxi⟩
      simp only [ρ, MonoidHom.coe_comp, Function.comp_apply] at this
      simpa [map_inv₀] using this
  have hli := (linearIndependent_monoidHom R L).comp ρ hinj
  rw [Fintype.linearIndependent_iff] at hli
  have hz := hli (fun i => (e i : L) * τ i π) (by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    have ha : v (π * (a : k)) < 1 := by
      rw [v.map_mul]
      calc v π * v (a : k) ≤ v π * 1 := by gcongr; exact a.2
        _ = v π := mul_one _
        _ < 1 := h1
    have := hS _ ha
    simp only [map_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ρ, mul_assoc])
  funext i
  have hi := hz i
  have hπ : τ i π ≠ 0 := (map_ne_zero (τ i)).2 h0
  have : (e i : L) = 0 := by
    rcases mul_eq_zero.1 hi with h | h
    · exact h
    · exact absurd h hπ
  simpa using this
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Loc
theorem _root_.solution :
    ∀ {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {w : Plc F} (h : IsPlaceOver A w), (∃ a, IsLocalArtin h a) → ∀ (κ : ↥(Dec (F := F) A) →* (Qbar l)ˣ) (wt wt' : Emb l w → ℤ), IsLocAlg h κ wt → IsLocAlg h κ wt' → wt = wt' := by
  intro F Ω _ _ _ _ _ l _ A w h ha0 κ wt wt' hw hw'
  classical
  obtain ⟨a, ha⟩ := ha0
  obtain ⟨ph, hph⟩ := hw
  obtain ⟨ph', hph'⟩ := hw'
  haveI : Finite (Emb l w) := finite_emb l w
  letI : Fintype (Emb l w) := Fintype.ofFinite _
  let K : Subgroup ↥(Ine (F := F) A) := ph.ker ⊓ ph'.ker
  haveI : CompactSpace ↥(Ine (F := F) A) :=
    isCompact_iff_compactSpace.mp (isClosed_Ine (F := F) A).isCompact
  have hKo : IsOpen (K : Set ↥(Ine (F := F) A)) := hph.1.inter hph'.1
  haveI : Finite (↥(Ine (F := F) A) ⧸ K) := Subgroup.quotient_finite_of_isOpen K hKo
  haveI : K.Normal := Subgroup.normal_inf_normal _ _
  have hm0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hrel : ∀ σ : ↥(Ine (F := F) A), ∏ τ : Emb l w,
      (τ.1 (a (ineIncl h σ) : HeightOneSpectrum.adicCompletion F w)) ^ ((K.index : ℤ) * (wt' τ - wt τ)) = 1 := by
    intro σ
    have hmem := K.pow_index_mem σ
    have hk1 : ph (σ ^ K.index) = 1 := hmem.1
    have hk2 : ph' (σ ^ K.index) = 1 := hmem.2
    have e1 := hph.2 a ha (σ ^ K.index)
    have e2 := hph'.2 a ha (σ ^ K.index)
    rw [hk1, mul_one] at e1
    rw [hk2, mul_one] at e2
    have e := e1.symm.trans e2
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype] at e
    simp only [map_pow, Units.val_pow_eq_pow_val] at e
    have hy : ((a (ineIncl h σ)) : HeightOneSpectrum.adicCompletion F w) ≠ 0 := Units.ne_zero _
    have hne : ∀ τ : Emb l w, τ.1 ((a (ineIncl h σ)) : HeightOneSpectrum.adicCompletion F w) ≠ 0 :=
      fun τ => (map_ne_zero τ.1).2 hy
    have hsp : ∀ τ : Emb l w, τ.1 ((a (ineIncl h σ)) : HeightOneSpectrum.adicCompletion F w) ^ ((K.index : ℤ) * (wt' τ - wt τ)) =
        (τ.1 ((a (ineIncl h σ)) : HeightOneSpectrum.adicCompletion F w) ^ K.index) ^ (-wt τ) /
        (τ.1 ((a (ineIncl h σ)) : HeightOneSpectrum.adicCompletion F w) ^ K.index) ^ (-wt' τ) := by
      intro τ
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_sub₀ (hne τ)]
      congr 1
      ring
    simp only [hsp]
    rw [Finset.prod_div_distrib, e, div_self (Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (pow_ne_zero _ (hne τ)))]
  obtain ⟨γ, hγ0, hγ1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := HeightOneSpectrum.adicCompletion F w)
  obtain ⟨π, hπ⟩ := ValuativeRel.valuation_surjective γ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact hγ0.ne hπ
  have he := indep (ValuativeRel.valuation (HeightOneSpectrum.adicCompletion F w)) π hπ0 (hπ ▸ hγ1)
    (fun τ : Emb l w => τ.1) Subtype.val_injective (fun τ => (K.index : ℤ) * (wt' τ - wt τ)) (by
      intro u hu
      have hu0 : u ≠ 0 := by
        rintro rfl
        rw [map_zero] at hu
        exact zero_ne_one hu
      have hord : GlobalTheory.SmGL.ord _ (Units.mk0 u hu0) = 0 := GlobalTheory.SmGL.ord_eq_zero_iff.2 (by simpa using hu)
      obtain ⟨ρ, hρ⟩ := ha.surj (Units.mk0 u hu0)
      have hdeg : deg ρ = 0 := by
        have := ha.ord_eq ρ
        rw [hρ, hord] at this
        omega
      have hI : (ρ : G F Ω) ∈ Ine (F := F) A :=
        actsAs_zero_iff.1 (actsAs_of_deg (a := 0) (b := 0) (by simp [hdeg]))
      have hr : ineIncl h ⟨(ρ : G F Ω), hI⟩ = ρ := Subtype.ext rfl
      have := hrel ⟨(ρ : G F Ω), hI⟩
      rw [hr, hρ] at this
      simpa using this)
  funext τ
  have hτ := congrFun he τ
  simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hτ
  rcases hτ with hτ | hτ
  · exact absurd hτ hm0
  · exact (sub_eq_zero.1 hτ).symm
end UpperTheory.V.Loc
