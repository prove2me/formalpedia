-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.jqTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:35.901425+00:00
-- url     : https://prove2.me/submissions/45d9a22a-c1d3-470e-8ac1-2f6dff142260

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_f5.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomSum
import Definitions.hex_3c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomCard
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_00.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqTheta
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_d8.hex_03.Thm_Formalism_FN_unit_norm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7b.hex_fe.Thm_Formalism_L2_NC_HC_At_inv
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_44.hex_1f.Thm_GlobalTheory_SmGL_UnramFixed_jacB_apply
import Theorems.hex_a6.hex_3d.Thm_GlobalTheory_SmGL_modulus_pos
import Theorems.hex_b6.hex_48.Thm_GlobalTheory_SmGL_nabs_eq_one
import Theorems.hex_0f.hex_91.Thm_GlobalTheory_SmGL_val_deltaHalf
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_SplitWeil_nabs_uniformiser
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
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
import Theorems.hex_d7.hex_c1.Thm_UpperTheory_V_AlgebraTools_domCard
import Theorems.hex_ad.hex_88.Thm_UpperTheory_V_AlgebraTools_domSum
import Theorems.hex_79.hex_ab.Thm_UpperTheory_V_AlgebraTools_exists_isUnif
import Theorems.hex_9a.hex_af.Thm_UpperTheory_V_AlgebraTools_heckePairIwC
import Theorems.hex_c6.hex_5d.Thm_UpperTheory_V_AlgebraTools_hkApply
import Theorems.hex_29.hex_c9.Thm_UpperTheory_V_AlgebraTools_memIwC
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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


section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools GlobalTheory.PRep
section SlopeTestRemainingChoices
private theorem jq_gen {T W J : Type} [CommGroup T] [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]
    (θ : T →* (Module.End ℂ W)ˣ) (σ : Representation ℂ T J) (δ : T →* ℂˣ) (q : W →ₗ[ℂ] J) :
    ∃ S : Subgroup T, ∀ t, t ∈ S ↔ ∀ v, q ((θ t : Module.End ℂ W) v) = (((δ t)⁻¹ : ℂˣ) : ℂ) • σ t (q v) := by
  refine ⟨{ carrier := {t | ∀ v, q ((θ t : Module.End ℂ W) v) = (((δ t)⁻¹ : ℂˣ) : ℂ) • σ t (q v)}
            one_mem' := ?one, mul_mem' := ?mul, inv_mem' := ?inv }, fun t => Iff.rfl⟩
  case one =>
    intro v
    simp
  case mul =>
    intro a b ha hb v
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    have e1 : ((θ (a * b) : Module.End ℂ W) v) = (θ a : Module.End ℂ W) ((θ b : Module.End ℂ W) v) := by
      rw [map_mul, Units.val_mul, Module.End.mul_apply]
    rw [e1, ha, hb, map_smul, smul_smul, map_mul, map_mul, Module.End.mul_apply, mul_inv, Units.val_mul, mul_comm]
  case inv =>
    intro a ha v
    simp only [Set.mem_setOf_eq] at ha ⊢
    have h := ha ((θ a⁻¹ : Module.End ℂ W) v)
    have e1 : (θ a : Module.End ℂ W) ((θ a⁻¹ : Module.End ℂ W) v) = v := by
      rw [← Module.End.mul_apply, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Module.End.one_apply]
    rw [e1] at h
    have h2 := congrArg (fun w => (((δ a : ℂˣ) : ℂ)) • σ a⁻¹ w) h
    rw [map_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply] at h2
    rw [← h2, map_inv δ a, inv_inv]
private theorem jq_sum {n : ℕ} (a : Fin n → ℤ) (ha : Antitone a) :
    ((∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (a p.1 - a p.2).toNat : ℕ) : ℤ) =
      ∑ i, a i * modExp (fun _ : Fin n => Unit) i := by
  have hnn : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      ((a p.1 - a p.2).toNat : ℤ) = a p.1 - a p.2 := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (ha hp.2.le))
  push_cast
  rw [Finset.sum_congr rfl hnn, Finset.sum_sub_distrib]
  simp only [GlobalTheory.SmGL.modExp, Fintype.card_unit, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem jq_delta {x : kˣ} (hx : IsUnif x) (a : Fin n → ℤ) :
    (deltaHalf k (fun _ : Fin n => Unit) (leviTorus k (Fin n) fun i => x ^ a i) : ℂ) *
      (deltaHalf k (fun _ : Fin n => Unit) (leviTorus k (Fin n) fun i => x ^ a i) : ℂ) *
      (resCard k : ℂ) ^ (∑ i, a i * modExp (fun _ : Fin n => Unit) i) = 1 := by
  rw [val_deltaHalf, ← Complex.ofReal_mul, Real.mul_self_sqrt (modulus_pos k _).le]
  unfold modulus
  have hdet : ∀ i, GeneralLinearGroup.det ((leviTorus k (Fin n) fun i => x ^ a i) i) = x ^ a i := by
    intro i
    simp [leviTorus]
  simp only [hdet]
  have hn : ∀ z : ℤ, nabs k (x ^ z) = (nabs k x) ^ z := by
    intro z
    simp [GlobalTheory.SplitWeil.nabs, map_zpow, NNReal.coe_zpow]
  obtain ⟨p, hp, hpx⟩ := hx
  have hnx : nabs k x = ((resCard k : ℝ))⁻¹ := GlobalTheory.SplitWeil.nabs_uniformiser hp hpx.symm
  have hq : (0 : ℝ) < resCard k := by
    rw [← inv_pos, ← hnx]
    exact nabs_pos' k x
  have key : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), ∏ i ∈ s, (resCard k : ℝ) ^ f i = (resCard k : ℝ) ^ ∑ i ∈ s, f i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hq.ne']
  simp only [hn, hnx, _root_.inv_zpow', ← _root_.zpow_mul]
  rw [key, ← Complex.ofReal_natCast, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← zpow_add₀ hq.ne']
  simp [neg_mul, Finset.sum_neg_distrib]
private theorem jq_card {G : Type} [Group G] (I : Subgroup G) (d : G) (h : FinOrb I I d) (s : Finset G)
    (hs : ∀ v : fixd (Representation.trivial ℤ G ℤ) I,
      (hk (Representation.trivial ℤ G ℤ) I d v : ℤ) = ∑ u ∈ s, Representation.trivial ℤ G ℤ (u * d) v) :
    s.card = (MulAction.orbit I (d : G ⧸ I)).ncard := by
  have hfin : (MulAction.orbit I (d : G ⧸ I)).Finite := h
  haveI : Finite (MulAction.orbit I (d : G ⧸ I)) := hfin.to_subtype
  letI : Fintype (MulAction.orbit I (d : G ⧸ I)) := Fintype.ofFinite _
  have hv : (1 : ℤ) ∈ fixd (Representation.trivial ℤ G ℤ) I := fun u _ => rfl
  have h1 := hs ⟨1, hv⟩
  have e := (hkApply ℤ G ℤ (Representation.trivial ℤ G ℤ) I I d h).1 ⟨1, hv⟩
  have e2 : (hk (Representation.trivial ℤ G ℤ) I d ⟨1, hv⟩ : ℤ) = (hk2 (Representation.trivial ℤ G ℤ) I I d ⟨1, hv⟩ : ℤ) := rfl
  rw [e2, e] at h1
  simp only [UpperTheory.V.Hi.dc, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Representation.trivial_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  have h2 : (Fintype.card (MulAction.orbit I (d : G ⧸ I)) : ℤ) = (s.card : ℤ) := h1
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact_mod_cast h2.symm
private theorem jq_dom (C : Subgroup 𝓀[k]ˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V) (t : Fin n → kˣ) (ht : Dom t) (v : fixd π (iwC k n C)) :
    (Submodule.Quotient.mk (hk π (iwC k n C) (diagT k (Fin n) t) v : V) : Jacquet π (unipB k (Fin n))) =
      ((MulAction.orbit (iwC k n C) ((diagT k (Fin n) t : GL (Fin n) k) : GL (Fin n) k ⧸ iwC k n C)).ncard : ℂ) •
        jacBU π t (Submodule.Quotient.mk (v : V)) := by
  obtain ⟨s, hsU, -, hsum⟩ := domSum k n t ht
  have hfin : FinOrb (iwC k n C) (iwC k n C) (diagT k (Fin n) t) := (heckePairIwC k n C).1 _
  have hcard := jq_card (iwC k n C) (diagT k (Fin n) t) hfin s
    (fun v => hsum C ℤ ℤ (Representation.trivial ℤ (GL (Fin n) k) ℤ) v)
  have hu : ∀ u ∈ s, (Submodule.Quotient.mk (π (u * diagT k (Fin n) t) (v : V)) : Jacquet π (unipB k (Fin n))) =
      Submodule.Quotient.mk (π (diagT k (Fin n) t) (v : V)) := by
    intro u hu
    rw [Submodule.Quotient.eq, map_mul, Module.End.mul_apply]
    apply Submodule.subset_span
    refine ⟨⟨u, (Subgroup.mem_inf.mp (hsU u hu)).1⟩, π (diagT k (Fin n) t) (v : V), ?_⟩
    simp
  rw [hsum C ℂ V π v, ← hcard, jacBU_mk, ← Submodule.mkQ_apply, map_sum]
  simp only [Submodule.mkQ_apply]
  rw [Finset.sum_congr rfl hu, Finset.sum_const, Nat.cast_smul_eq_nsmul]
private theorem unif_lt {x : kˣ} (hx : IsUnif x) : valuation k (x : k) < 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  rw [← hpx]
  exact (Valuation.integer.integers (valuation k)).valuation_irreducible_lt_one hp
private theorem unif_dec {x : kˣ} (hx : IsUnif x) (y : kˣ) :
    ∃ a : ℤ, valuation k (y : k) = valuation k (x : k) ^ a := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hO := Valuation.integer.integers (valuation k)
  have hint : ∀ z : 𝒪[k], z ≠ 0 → ∃ m : ℕ, valuation k (algebraMap 𝒪[k] k z) = valuation k (x : k) ^ m := by
    intro z hz
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hp
    refine ⟨m, ?_⟩
    rw [map_mul, map_pow, map_mul, map_pow, hO.valuation_unit, one_mul, hpx]
  rcases le_total (valuation k (y : k)) 1 with h | h
  · have hy : (y : k) ∈ 𝒪[k] := (Valuation.mem_integer_iff _ _).mpr h
    obtain ⟨m, hm⟩ := hint ⟨y, hy⟩ (fun h0 => y.ne_zero (congrArg Subtype.val h0))
    have hm' : valuation k (y : k) = valuation k (x : k) ^ m := hm
    exact ⟨m, by rw [zpow_natCast]; exact hm'⟩
  · have h' : valuation k ((y⁻¹ : kˣ) : k) ≤ 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_le_one_of_one_le₀ h
    have hy : ((y⁻¹ : kˣ) : k) ∈ 𝒪[k] := (Valuation.mem_integer_iff _ _).mpr h'
    obtain ⟨m, hm⟩ := hint ⟨_, hy⟩ (fun h0 => (y⁻¹).ne_zero (congrArg Subtype.val h0))
    refine ⟨-(m : ℤ), ?_⟩
    have hm' : valuation k ((y⁻¹ : kˣ) : k) = valuation k (x : k) ^ m := hm
    rw [Units.val_inv_eq_inv_val, map_inv₀] at hm'
    rw [_root_.zpow_neg, zpow_natCast, ← hm', inv_inv]
private theorem dom_zpow {x : kˣ} (hx : IsUnif x) {a : Fin n → ℤ} (ha : Antitone a) : Dom fun i => x ^ a i := by
  intro i j hij
  have h0 : 0 < valuation k (x : k) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 x.ne_zero)
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
  exact (zpow_le_zpow_iff_right_of_lt_one₀ h0 (unif_lt hx)).2 (ha hij)
private theorem unit_norm (C : Subgroup 𝓀[k]ˣ) (u : Fin n → kˣ) (hu : ∀ i, valuation k (u i : k) = 1) :
    diagT k (Fin n) u ∈ Subgroup.normalizer (iwC k n C : Set (GL (Fin n) k)) := by
  obtain ⟨_, htop, hconj, hunit⟩ := memIwC k n C
  have hI : diagT k (Fin n) u ∈ iwahori k (Fin n) := by
    rw [← htop]
    unfold UpperTheory.V.AlgebraTools.iwC
    apply Subgroup.mem_sup_right
    exact Subgroup.mem_map_of_mem _ ((Subgroup.mem_pi _).mpr (fun i _ => (hunit (u i)).mpr (hu i)))
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    exact hconj _ hI _ hh
  · intro hh
    have h2 := hconj _ (inv_mem hI) _ hh
    simpa [mul_assoc] using h2
private theorem anti_diff (a : Fin n → ℤ) : ∃ b : Fin n → ℤ, Antitone b ∧ Antitone (a + b) := by
  set M : ℤ := ∑ k, |a k| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hle : ∀ i, |a i| ≤ M := fun i =>
    Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨fun i => -(2 * M * ((i : ℕ) : ℤ)), ?_, ?_⟩
  · intro i j hij
    have h1 : (i : ℕ) ≤ (j : ℕ) := hij
    have h2 : ((i : ℕ) : ℤ) ≤ ((j : ℕ) : ℤ) := by exact_mod_cast h1
    dsimp only
    nlinarith
  · intro i j hij
    simp only [Pi.add_apply]
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · have h1 : (i : ℕ) < (j : ℕ) := h
      have h2 : ((i : ℕ) : ℤ) + 1 ≤ ((j : ℕ) : ℤ) := by omega
      have hi := abs_le.mp (hle i)
      have hj := abs_le.mp (hle j)
      nlinarith [hi.1, hi.2, hj.1, hj.2]
end SlopeTestRemainingChoices
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools GlobalTheory.PRep
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), ∀ θ : (Fin n → kˣ) →* (Module.End ℂ (fixd π (iwC k n C)))ˣ, (∀ t, Dom t → (θ t : Module.End ℂ (fixd π (iwC k n C))) = hk π (iwC k n C) (diagT k (Fin n) t)) → ∀ (t : Fin n → kˣ) (v : fixd π (iwC k n C)), (Submodule.Quotient.mk ((θ t : Module.End ℂ (fixd π (iwC k n C))) v : V) : Jacquet π (unipB k (Fin n))) = (((((deltaHalf k fun _ : Fin n => Unit).comp (leviTorus k (Fin n)).toMonoidHom) t)⁻¹ : ℂˣ) : ℂ) • jacB π t (Submodule.Quotient.mk (v : V) : Jacquet π (unipB k (Fin n))) := by
  intro k _ _ _ _ n C V _ _ π θ hθ t v
  let q : fixd π (iwC k n C) →ₗ[ℂ] Jacquet π (unipB k (Fin n)) :=
    (Submodule.mkQ _).comp (Submodule.subtype _)
  have hq : ∀ w, q w = Submodule.Quotient.mk (w : V) := fun w => rfl
  obtain ⟨S, hS⟩ := jq_gen θ (jacB π) ((deltaHalf k fun _ : Fin n => Unit).comp (leviTorus k (Fin n)).toMonoidHom) q
  suffices hall : ∀ t, t ∈ S from (hS t).mp (hall t) v
  obtain ⟨x, hx⟩ := exists_isUnif (k := k)
  have hA : ∀ a : Fin n → ℤ, Antitone a → (fun i => x ^ a i) ∈ S := by
    intro a ha
    rw [hS]
    intro w
    have hdom := dom_zpow hx ha
    rw [hθ _ hdom, hq, hq, jq_dom C π _ hdom w, UnramFixed.jacB_apply, smul_smul]
    congr 1
    have hc : (MulAction.orbit (iwC k n C)
        ((diagT k (Fin n) (fun i => x ^ a i) : GL (Fin n) k) : GL (Fin n) k ⧸ iwC k n C)).ncard =
        resCard k ^ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (a p.1 - a p.2).toNat :=
      domCard k n C x hx a ha
    rw [hc, Nat.cast_pow, ← zpow_natCast, jq_sum a ha, Units.val_inv_eq_inv_val, ← mul_inv]
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm]
    exact jq_delta hx a
  have hB : ∀ u : Fin n → kˣ, (∀ i, valuation k (u i : k) = 1) → u ∈ S := by
    intro u hu
    rw [hS]
    intro w
    have hdom : Dom u := fun i j _ => by rw [hu i, hu j]
    rw [hθ _ hdom, hq, hq, jq_dom C π _ hdom w, UnramFixed.jacB_apply, smul_smul]
    congr 1
    have hδ1 : ((deltaHalf k fun _ : Fin n => Unit) (leviTorus k (Fin n) u) : ℂ) = 1 := by
      rw [val_deltaHalf]
      unfold modulus
      have hdet : ∀ i, GeneralLinearGroup.det ((leviTorus k (Fin n) u) i) = u i := by
        intro i
        simp [leviTorus]
      have hn : ∀ i, nabs k (u i) = 1 := fun i => nabs_eq_one k (hu i)
      simp [hdet, hn]
    have horb : (MulAction.orbit (iwC k n C)
        ((diagT k (Fin n) u : GL (Fin n) k) : GL (Fin n) k ⧸ iwC k n C)).ncard = 1 := by
      have hN := unit_norm C u hu
      rw [Set.ncard_eq_one]
      refine ⟨((diagT k (Fin n) u : GL (Fin n) k) : GL (Fin n) k ⧸ iwC k n C), ?_⟩
      ext y
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, rfl⟩
        show (((g : GL (Fin n) k) * diagT k (Fin n) u : GL (Fin n) k) : GL (Fin n) k ⧸ iwC k n C) = _
        rw [QuotientGroup.eq]
        exact (Subgroup.mem_normalizer_iff.mp hN _).mpr (by simpa [mul_assoc] using g.2)
      · rintro rfl
        exact MulAction.mem_orbit_self _
    rw [horb, Units.val_inv_eq_inv_val]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hδ1]
    simp
  intro t
  choose c hc using fun i => unif_dec hx (t i)
  obtain ⟨b, hb, hcb⟩ := anti_diff c
  have hx0 : valuation k (x : k) ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
  let u : Fin n → kˣ := fun i => t i * x ^ (-c i)
  have hu : ∀ i, valuation k (u i : k) = 1 := by
    intro i
    simp only [u, Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hc i]
    rw [← zpow_add₀ hx0, add_neg_cancel, zpow_zero]
  have ht : t = (fun i => x ^ (c + b) i) * (fun i => x ^ b i)⁻¹ * u := by
    funext i
    simp only [u, Pi.mul_apply, Pi.inv_apply, Pi.add_apply, _root_.zpow_add, _root_.zpow_neg]
    rw [mul_inv_cancel_right, mul_comm (t i), mul_inv_cancel_left]
  rw [ht]
  exact S.mul_mem (S.mul_mem (hA _ hcb) (S.inv_mem (hA _ hb))) (hB u hu)
end UpperTheory.V.AlgebraTools
