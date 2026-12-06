-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.So.charShape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:18:46.899588+00:00
-- url     : https://prove2.me/submissions/c67a833a-93ae-4c17-a302-da74a6cec24a

import Definitions.hex_08.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_UnitaryThreeTestFunctionHeckeRelations
import Definitions.hex_06.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_ExpoEq
import Definitions.hex_5d.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_CharShape
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_CNorm_IsKum_pow_apply
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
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
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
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
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_c6.hex_d2.Thm_UpperTheory_V_Z_Sym_So_expoEq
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
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Sym.So.CS
section One
variable {G : Type} [CommGroup G]
end One
section Main
variable {I : Type}
variable {S : Finset I} {G : I → Type} [∀ v, CommGroup (G v)]
namespace D
variable (L : D S G)
variable {L}
variable {χ : (∀ v, Fin 3 → G v) → ℂ}
section X
variable {X : (∀ v, Fin 3 → G v) →* ℂˣ}
end X
end D
end Main
section Ord
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Ord
end UpperTheory.V.Z.Sym.So.CS
private theorem dom_of_valuation_monotone_fin_three {k : Type} [Field k] [ValuativeRel k] {x : Fin 3 → kˣ}
    (h01 : valuation k (x 0 : k) ≤ valuation k (x 1 : k))
    (h12 : valuation k (x 1 : k) ≤ valuation k (x 2 : k)) : Dom x := by
  unfold Dom
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact le_rfl
    | exact h01
    | exact h12
    | exact h01.trans h12
    | exact absurd hij (by decide)
private theorem dom_mul' {k : Type} [Field k] [ValuativeRel k] {n : ℕ} {x y : Fin n → kˣ}
    (hx : Dom x) (hy : Dom y) : Dom (x * y) := by
  unfold Dom at *
  intro i j hij
  simp only [Pi.mul_apply, Units.val_mul, map_mul]
  exact mul_le_mul' (hx i j hij) (hy i j hij)
private theorem valuation_monotone_of_dom_fin_three {k : Type} [Field k] [ValuativeRel k] {x : Fin 3 → kˣ} (hx : Dom x) :
    valuation k (x 0 : k) ≤ valuation k (x 1 : k) ∧ valuation k (x 1 : k) ≤ valuation k (x 2 : k) := by
  unfold Dom at hx
  exact ⟨hx 0 1 (by decide), hx 1 2 (by decide)⟩
private theorem valuation_unif_eq_uniformizer' (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    valuation k (unif k : k) = ValuativeRel.uniformizer k := by
  unfold unif
  apply Classical.epsilon_spec (p := fun x : kˣ => valuation k (x : k) = ValuativeRel.uniformizer k)
  obtain ⟨y, hy⟩ := ValuativeRel.valuation_surjective (ValuativeRel.uniformizer k)
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact ValuativeRel.uniformizer_ne_zero hy.symm
  exact ⟨Units.mk0 y hy0, by simpa using hy⟩
private theorem valuation_unif_pos_and_lt_one (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] :
    0 < valuation k (unif k : k) ∧ valuation k (unif k : k) < 1 := by
  rw [valuation_unif_eq_uniformizer']
  exact ⟨ValuativeRel.uniformizer_pos, ValuativeRel.uniformizer_lt_one⟩
private theorem valuation_mul_unif_pow_inv_le_one_of_lt_sq (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {t : kˣ}
    (h : valuation k (t : k) < valuation k (unif k : k) ^ 2) :
    valuation k ((t * (unif k ^ 3)⁻¹ : kˣ) : k) ≤ 1 := by
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_mul, map_inv₀,
    map_pow]
  rw [valuation_unif_eq_uniformizer'] at h ⊢
  have hπ0 : 0 < ValuativeRel.uniformizer k := ValuativeRel.uniformizer_pos
  have h1 : valuation k (t : k) / ValuativeRel.uniformizer k ^ 2 < 1 :=
    (div_lt_one₀ (pow_pos hπ0 2)).mpr h
  have h2 := ValuativeRel.le_uniformizer_iff.mpr h1
  have h3 := (div_le_iff₀ (pow_pos hπ0 2)).mp h2
  rw [← div_eq_mul_inv, div_le_one₀ (pow_pos hπ0 3), pow_succ']
  exact h3
private theorem valuation_div_le_valuation_div_of_le {k : Type} [Field k] [ValuativeRel k] {a b c : kˣ}
    (h : valuation k (a : k) ≤ valuation k (b : k)) :
    valuation k ((a / c : kˣ) : k) ≤ valuation k ((b / c : kˣ) : k) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, Units.val_mul, Units.val_mul, map_mul, map_mul]
  exact mul_le_mul' h le_rfl
private theorem valuation_div_le_one_of_le {k : Type} [Field k] [ValuativeRel k] {a b : kˣ}
    (h : valuation k (a : k) ≤ valuation k (b : k)) :
    valuation k ((a / b : kˣ) : k) ≤ 1 := by
  have h1 := valuation_div_le_valuation_div_of_le (c := b) h
  rw [div_self', Units.val_one, map_one] at h1
  exact h1
private theorem one_le_valuation_inv_of_le_one {k : Type} [Field k] [ValuativeRel k] {a : kˣ}
    (h : valuation k (a : k) ≤ 1) : 1 ≤ valuation k ((a⁻¹ : kˣ) : k) := by
  have h1 := valuation_div_le_valuation_div_of_le (a := a) (b := 1) (c := a) (by rw [Units.val_one, map_one]; exact h)
  rw [div_self', one_div, Units.val_one, map_one] at h1
  exact h1
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.So.CS
namespace UpperTheory.V.Z.Sym.So
theorem _root_.solution :
    UpperTheory.V.Z.Sym.So.CharShape := by
  classical
  intro F _ _ Δ A hA χ hmul hlev hsg
  obtain ⟨e1, he1⟩ : ∃ e1 : Dat.Par F → ParN F 3, ∀ t v, e1 t v = ![t v, 1, 1] :=
    ⟨fun t v => ![t v, 1, 1], fun _ _ => rfl⟩
  obtain ⟨sc, hsc⟩ : ∃ sc : Dat.Par F → ParN F 3, ∀ z v, sc z v = ![z v, z v, z v] :=
    ⟨fun z v => ![z v, z v, z v], fun _ _ => rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ pp : Dat.Par F, ∀ v, pp v = unif (Kv v) :=
    ⟨fun v => unif (Kv v), fun _ => rfl⟩
  obtain ⟨hat, hhat⟩ : ∃ hat : ((v : A.Sg) → (Kv v.1)ˣ) → Dat.Par F,
      ∀ y v, hat y v = if h : v ∈ A.Sg then y ⟨v, h⟩ else (1 : (Kv v)ˣ) :=
    ⟨fun y v => if h : v ∈ A.Sg then y ⟨v, h⟩ else (1 : (Kv v)ˣ), fun _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ((v : A.Sg) → (Kv v.1)ˣ) → ParN F 3,
      ∀ y v, M y v = ![pp v, hat y v, (pp v)⁻¹] :=
    ⟨fun y v => ![pp v, hat y v, (pp v)⁻¹], fun _ _ => rfl⟩
  have hdm : ∀ {d d' : ParN F 3}, A.DomS d → A.DomS d' → A.DomS (d * d') :=
    fun hd hd' v hv => dom_mul' (hd v hv) (hd' v hv)
  have hχ1 : χ 1 = 1 := hlev 1 (fun v _ i => by simp [Subgroup.one_mem])
  have hπ : ∀ v, 0 < valuation (Kv v) ((pp v : (Kv v)ˣ) : Kv v) ∧
      valuation (Kv v) ((pp v : (Kv v)ˣ) : Kv v) < 1 := fun v => by
    rw [hpp]
    exact valuation_unif_pos_and_lt_one _
  have e1mul : ∀ t t', e1 (t * t') = e1 t * e1 t' := by
    intro t t'
    funext v i
    fin_cases i <;> simp [he1]
  have scmul : ∀ z z', sc (z * z') = sc z * sc z' := by
    intro z z'
    funext v i
    fin_cases i <;> simp [hsc]
  have de1 : ∀ t : Dat.Par F, (∀ v ∈ A.Sg, valuation (Kv v) ((t v : (Kv v)ˣ) : Kv v) ≤ 1) →
      A.DomS (e1 t) := by
    intro t ht v hv
    rw [he1]
    apply dom_of_valuation_monotone_fin_three <;> simp [ht v hv]
  have dsc : ∀ z, A.DomS (sc z) := by
    intro z v _
    rw [hsc]
    apply dom_of_valuation_monotone_fin_three <;> simp
  have σmul : ∀ z z', χ (sc (z * z')) = χ (sc z) * χ (sc z') := by
    intro z z'
    rw [scmul]
    exact hmul _ _ (dsc _) (dsc _)
  have hχsc : ∀ z, χ (sc z) * χ (sc z) = 1 := by
    intro z
    have hs : SD.sg (sc z) = sc z⁻¹ := by
      funext v i
      fin_cases i <;> simp [SD.sg, hsc]
    have h1 : sc (z * z⁻¹) = 1 := by
      rw [mul_inv_cancel]
      funext v i
      fin_cases i <;> simp [hsc]
    calc χ (sc z) * χ (sc z) = χ (sc z) * χ (SD.sg (sc z)) := by rw [hsg _ (dsc z)]
      _ = 1 := by rw [hs, ← σmul, h1, hχ1]
  have cone_le : ∀ t, A.Cone t → ∀ v ∈ A.Sg, valuation (Kv v) ((t v : (Kv v)ˣ) : Kv v) ≤ 1 := by
    intro t ht v hv
    have h1 := ht v hv
    have h2 := hπ v
    rw [hpp] at h2
    exact (h1.trans_le (pow_le_one₀ zero_le' h2.2.le)).le
  have dGeq : ∀ t y, A.dG t y = e1 (t * (pp ^ 3)⁻¹) * e1 pp * M y := by
    intro t y
    funext v i
    fin_cases i <;> simp [SD.dG, he1, hM, hhat, hpp] <;> group
  have e1eq : ∀ t, e1 t = e1 (t * (pp ^ 3)⁻¹) * e1 pp * e1 pp * e1 pp := by
    intro t
    funext v i
    fin_cases i <;> simp [he1] <;> group
  have dpp : A.DomS (e1 pp) := de1 pp (fun v _ => (hπ v).2.le)
  have dr : ∀ t, A.Cone t → A.DomS (e1 (t * (pp ^ 3)⁻¹)) := by
    intro t ht
    apply de1
    intro v hv
    have e : (t * (pp ^ 3)⁻¹) v = t v * (unif (Kv v) ^ 3)⁻¹ := by simp [hpp]
    rw [e]
    exact valuation_mul_unif_pow_inv_le_one_of_lt_sq (Kv v) (ht v hv)
  have dMy : ∀ y ∈ A.Ys, A.DomS (M y) := by
    intro y hy v hv
    have hyv : y ⟨v, hv⟩ ∈ A.Ry v := Fintype.mem_piFinset.mp hy ⟨v, hv⟩
    have hsq := hA.ry v hv
    unfold Lev.IsSqReps at hsq
    obtain ⟨h1, h2⟩ := hsq.1 _ hyv
    rw [hM]
    apply dom_of_valuation_monotone_fin_three
    · simpa [hhat, hv, hpp] using h1
    · have h3 := (one_le_inv₀ (hπ v).1).mpr (hπ v).2.le
      simp [hhat, hv]
      exact h2.trans h3
  refine ⟨(χ (e1 pp) ^ 2)⁻¹ * ∑ y ∈ A.Ys, χ (M y), fun t => χ (e1 t), ?_, ?_, ?_⟩
  · intro t t' ht ht'
    show χ (e1 (t * t')) = χ (e1 t) * χ (e1 t')
    rw [e1mul]
    exact hmul _ _ (de1 t (cone_le t ht)) (de1 t' (cone_le t' ht'))
  · intro t ht
    show ∑ y ∈ A.Ys, χ (A.dG t y) = (χ (e1 pp) ^ 2)⁻¹ * (∑ y ∈ A.Ys, χ (M y)) * χ (e1 t)
    have hr := dr t ht
    have hsum : ∀ y ∈ A.Ys, χ (A.dG t y) = χ (e1 (t * (pp ^ 3)⁻¹)) * χ (e1 pp) * χ (M y) := by
      intro y hy
      rw [dGeq, hmul _ _ (hdm hr dpp) (dMy y hy), hmul _ _ hr dpp]
    have hbeta : χ (e1 t) = χ (e1 (t * (pp ^ 3)⁻¹)) * χ (e1 pp) ^ 3 := by
      rw [e1eq t, hmul _ _ (hdm (hdm hr dpp) dpp) dpp, hmul _ _ (hdm hr dpp) dpp, hmul _ _ hr dpp]
      ring
    rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, hbeta]
    rcases eq_or_ne (χ (e1 pp)) 0 with hc | hc
    · simp [hc]
    · field_simp
  · intro hb a ha d hd
    have hc : χ (e1 pp) ≠ 0 := by
      rintro h
      apply hb
      simp [h]
    have hS : ∑ y ∈ A.Ys, χ (M y) ≠ 0 := by
      rintro h
      apply hb
      simp [h]
    obtain ⟨Aa, hAa⟩ : ∃ Aa : Dat.Par F → ℂ, ∀ u, Aa u =
        ∏ v ∈ A.Sg, ((a v (u v) : ℂ) * (absPow (Kv v) (-1) (u v) : ℂ)) := ⟨_, fun _ => rfl⟩
    have hAmul : ∀ u u', Aa (u * u') = Aa u * Aa u' := by
      intro u u'
      simp only [hAa, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      simp only [Pi.mul_apply, map_mul, Units.val_mul]
      ring
    have hAne : ∀ u, Aa u ≠ 0 := by
      intro u
      rw [hAa]
      exact Finset.prod_ne_zero_iff.mpr (fun v _ => mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    have hexS : ∀ t, A.exS a t = Aa t := by
      intro t
      rw [hAa]
      unfold SD.exS SD.dS
      exact Finset.prod_congr rfl (fun v _ => (expoEq (Kv v) (a v)).2.1 (t v))
    have hexG : ∀ d : ParN F 3, A.exG a d = Aa (fun v => d v 0 / d v 2) := by
      intro d
      rw [hAa]
      unfold SD.exG
      exact Finset.prod_congr rfl (fun v _ => (expoEq (Kv v) (a v)).1 (d v))
    have step1 : ∀ t : Dat.Par F, (∀ v ∈ A.Sg, valuation (Kv v) ((t v : (Kv v)ˣ) : Kv v) ≤ 1) →
        χ (e1 t) = Aa t := by
      intro t ht
      have hq : A.Cone (pp ^ 3) := by
        intro v hv
        have h := hπ v
        rw [hpp] at h
        simp only [Pi.pow_apply, hpp, Units.val_pow_eq_pow_val, map_pow]
        exact pow_lt_pow_right_of_lt_one₀ h.1 h.2 (by norm_num)
      have htq : A.Cone (t * pp ^ 3) := by
        intro v hv
        have h := hq v hv
        simp only [Pi.mul_apply, Units.val_mul, map_mul]
        calc _ ≤ 1 * valuation (Kv v) (((pp ^ 3) v : (Kv v)ˣ) : Kv v) := mul_le_mul' (ht v hv) le_rfl
          _ < _ := by rw [one_mul]; exact h
      have h1 : χ (e1 (t * pp ^ 3)) = A.exS a (t * pp ^ 3) := ha _ htq
      have h2 : χ (e1 (pp ^ 3)) = A.exS a (pp ^ 3) := ha _ hq
      rw [hexS] at h1 h2
      rw [e1mul, hmul _ _ (de1 t ht) (de1 _ (cone_le _ hq)), h2, hAmul] at h1
      exact mul_right_cancel₀ (hAne _) h1
    have step3 : ∀ d : ParN F 3, A.DomS d →
        χ d = Aa (fun v => d v 0 / d v 2) * χ (sc (fun v => d v 1)) := by
      intro d hd
      obtain ⟨x, hx⟩ : ∃ x : Dat.Par F, x = fun v => d v 0 / d v 2 := ⟨_, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : Dat.Par F, w = fun v => d v 1 / d v 2 := ⟨_, rfl⟩
      rw [← hx]
      have hvx : ∀ v ∈ A.Sg, valuation (Kv v) ((x v : (Kv v)ˣ) : Kv v) ≤
          valuation (Kv v) ((w v : (Kv v)ˣ) : Kv v) ∧
          valuation (Kv v) ((w v : (Kv v)ˣ) : Kv v) ≤ 1 := by
        intro v hv
        obtain ⟨h01, h12⟩ := valuation_monotone_of_dom_fin_three (hd v hv)
        subst hx hw
        refine ⟨valuation_div_le_valuation_div_of_le h01, ?_⟩
        exact valuation_div_le_one_of_le h12
      obtain ⟨X, hX⟩ : ∃ X : ParN F 3, ∀ v, X v = ![x v, w v, 1] := ⟨_, fun _ => rfl⟩
      obtain ⟨T, hT⟩ : ∃ T : ParN F 3, ∀ v, T v = ![w v, w v, 1] := ⟨_, fun _ => rfl⟩
      obtain ⟨N, hN⟩ : ∃ N : ParN F 3, ∀ v, N v = ![1, 1, (w v)⁻¹] := ⟨_, fun _ => rfl⟩
      have dX : A.DomS X := by
        intro v hv
        rw [hX]
        apply dom_of_valuation_monotone_fin_three <;> simp [(hvx v hv).1, (hvx v hv).2]
      have dT : A.DomS T := by
        intro v hv
        rw [hT]
        apply dom_of_valuation_monotone_fin_three <;> simp [(hvx v hv).2]
      have dN : A.DomS N := by
        intro v hv
        rw [hN]
        apply dom_of_valuation_monotone_fin_three
        · simp
        · simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          exact one_le_valuation_inv_of_le_one (hvx v hv).2
      have dxw : ∀ v ∈ A.Sg, valuation (Kv v) (((x / w) v : (Kv v)ˣ) : Kv v) ≤ 1 := by
        intro v hv
        rw [Pi.div_apply]
        exact valuation_div_le_one_of_le (hvx v hv).1
      have eq1 : d = X * sc (fun v => d v 2) := by
        funext v i
        fin_cases i <;> simp [hsc, hX, hx, hw]
      have eq2 : X = e1 (x / w) * T := by
        funext v i
        fin_cases i <;> simp [he1, hX, hT]
      have eq3 : T = sc w * N := by
        funext v i
        fin_cases i <;> simp [hsc, hT, hN]
      have eq4 : SD.sg N = e1 w := by
        funext v i
        fin_cases i <;> simp [SD.sg, he1, hN]
      have eq5 : x / w * w = x := by simp
      have eq6 : w * (fun v => d v 2) = fun v => d v 1 := by
        funext v
        simp [hw]
      calc χ d = χ (X * sc (fun v => d v 2)) := congrArg χ eq1
        _ = χ X * χ (sc (fun v => d v 2)) := hmul _ _ dX (dsc _)
        _ = Aa (x / w) * (χ (sc w) * Aa w) * χ (sc (fun v => d v 2)) := by
          rw [eq2, hmul _ _ (de1 _ dxw) dT, step1 _ dxw, eq3, hmul _ _ (dsc _) dN, ← hsg _ dN, eq4,
            step1 w (fun v hv => (hvx v hv).2)]
        _ = Aa (x / w * w) * χ (sc (w * fun v => d v 2)) := by
          rw [hAmul, σmul]
          ring
        _ = Aa x * χ (sc (fun v => d v 1)) := by rw [eq5, eq6]
    have step4 : ∀ y ∈ A.Ys, χ (M y) = Aa (fun v => pp v / (pp v)⁻¹) * χ (sc (hat y)) := by
      intro y hy
      rw [step3 _ (dMy y hy)]
      have e1' : (fun v => M y v 0 / M y v 2) = fun v => pp v / (pp v)⁻¹ := by
        funext v
        simp [hM]
      have e2' : (fun v => M y v 1) = hat y := by
        funext v
        simp [hM]
      rw [e1', e2']
    have hsum : ∑ y ∈ A.Ys, χ (sc (hat y)) ≠ 0 := by
      intro h
      apply hS
      rw [Finset.sum_congr rfl step4, ← Finset.mul_sum, h, mul_zero]
    have step5 : ∀ z, χ (sc z) = 1 := by
      intro z0
      by_contra hne
      have hneg : χ (sc z0) = -1 := (mul_self_eq_one_iff.mp (hχsc z0)).resolve_left hne
      apply hsum
      have hsq : ∀ (w : A.Sg) (u : (Kv w.1)ˣ), ∃! y, y ∈ A.Ry w.1 ∧
          ∃ s : (Kv w.1)ˣ, u / (y * s ^ 2) ∈ (A.V w.1).H := by
        intro w u
        have h := hA.ry w.1 w.2
        unfold Lev.IsSqReps at h
        exact h.2 u
      choose rep hrepR sq hsqH using fun w u => (hsq w u).exists
      have hinv : ∀ (w : A.Sg) (g y : (Kv w.1)ˣ), y ∈ A.Ry w.1 →
          rep w (g⁻¹ * rep w (g * y)) = y := by
        intro w g y hy
        symm
        refine (hsq w _).unique ⟨hy, (sq w (g * y))⁻¹, ?_⟩ ⟨hrepR w _, sq w _, hsqH w _⟩
        have h := (A.V w.1).H.inv_mem (hsqH w (g * y))
        have e : g⁻¹ * rep w (g * y) / (y * (sq w (g * y))⁻¹ ^ 2) =
            (g * y / (rep w (g * y) * sq w (g * y) ^ 2))⁻¹ := by
          ext
          push_cast
          field_simp
        rw [e]
        exact h
      obtain ⟨φ, hφ⟩ : ∃ φ : ((v : A.Sg) → (Kv v.1)ˣ) → ((v : A.Sg) → (Kv v.1)ˣ),
          ∀ y w, φ y w = rep w (z0 w.1 * y w) := ⟨_, fun _ _ => rfl⟩
      obtain ⟨ψ, hψ⟩ : ∃ ψ : ((v : A.Sg) → (Kv v.1)ˣ) → ((v : A.Sg) → (Kv v.1)ˣ),
          ∀ y w, ψ y w = rep w ((z0 w.1)⁻¹ * y w) := ⟨_, fun _ _ => rfl⟩
      have memφ : ∀ y, φ y ∈ A.Ys := fun y =>
        Fintype.mem_piFinset.mpr (fun w => by rw [hφ]; exact hrepR w _)
      have memψ : ∀ y, ψ y ∈ A.Ys := fun y =>
        Fintype.mem_piFinset.mpr (fun w => by rw [hψ]; exact hrepR w _)
      have φψ : ∀ y ∈ A.Ys, φ (ψ y) = y := by
        intro y hy
        funext w
        rw [hφ, hψ]
        have := hinv w (z0 w.1)⁻¹ (y w) (Fintype.mem_piFinset.mp hy w)
        rw [inv_inv] at this
        exact this
      have ψφ : ∀ y ∈ A.Ys, ψ (φ y) = y := by
        intro y hy
        funext w
        rw [hψ, hφ]
        exact hinv w (z0 w.1) (y w) (Fintype.mem_piFinset.mp hy w)
      have hflip : ∀ y ∈ A.Ys, χ (sc (hat (φ y))) = -χ (sc (hat y)) := by
        intro y hy
        obtain ⟨Sq, hSq⟩ : ∃ Sq : Dat.Par F, ∀ v, Sq v =
            if h : v ∈ A.Sg then sq ⟨v, h⟩ (z0 v * y ⟨v, h⟩) else (1 : (Kv v)ˣ) := ⟨_, fun _ => rfl⟩
        obtain ⟨L, hL⟩ : ∃ L : Dat.Par F, L = (hat (φ y) * Sq * Sq)⁻¹ * (z0 * hat y) := ⟨_, rfl⟩
        have hLv : ∀ v ∈ A.Sg, L v ∈ (A.V v).H := by
          intro v hv
          have h := hsqH ⟨v, hv⟩ (z0 v * y ⟨v, hv⟩)
          have e : L v = z0 v * y ⟨v, hv⟩ / (rep ⟨v, hv⟩ (z0 v * y ⟨v, hv⟩) *
              sq ⟨v, hv⟩ (z0 v * y ⟨v, hv⟩) ^ 2) := by
            rw [hL]
            simp only [Pi.mul_apply, Pi.inv_apply, hhat, hSq, dif_pos hv, hφ]
            ext
            push_cast
            field_simp
          rw [e]
          exact h
        have hLlev : χ (sc L) = 1 := by
          apply hlev
          intro v hv i
          rw [hsc]
          fin_cases i <;> simpa using hLv v hv
        have hdec : z0 * hat y = hat (φ y) * Sq * Sq * L := by
          rw [hL, mul_inv_cancel_left]
        have key : χ (sc z0) * χ (sc (hat y)) = χ (sc (hat (φ y))) := by
          rw [← σmul, hdec, σmul, σmul, σmul, hLlev, mul_one, mul_assoc, hχsc, mul_one]
        rw [hneg] at key
        linear_combination -key
      have hperm : ∑ y ∈ A.Ys, χ (sc (hat y)) = ∑ y ∈ A.Ys, χ (sc (hat (φ y))) :=
        Finset.sum_nbij' ψ φ (fun y _ => memψ y) (fun y _ => memφ y) φψ ψφ
          (fun y hy => by rw [φψ y hy])
      have h1 : ∑ y ∈ A.Ys, χ (sc (hat y)) = -∑ y ∈ A.Ys, χ (sc (hat y)) := by
        conv_lhs => rw [hperm]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl hflip
      linear_combination h1 / 2
    rw [hexG, step3 d hd, step5, mul_one]
end UpperTheory.V.Z.Sym.So
