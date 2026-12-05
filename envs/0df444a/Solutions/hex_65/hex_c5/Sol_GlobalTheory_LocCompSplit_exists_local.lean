-- Prove2me | solution 1 for GlobalTheory.LocCompSplit.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:56:37.392981+00:00
-- url     : https://prove2.me/submissions/2258470a-4716-43a4-8a44-d3a0e37a9ea7

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgHomEqOrConj
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplEquiv
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceCompletionEquivUnique
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomTrivOutsideLoc
import Definitions.hex_1a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfSupportedAtSplit
import Definitions.hex_fc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteOfLocEqOne
import Definitions.hex_1e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongOfLoc
import Definitions.hex_f1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceProjMemIntegersOfIntegral
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongInvMul
import Definitions.hex_5f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompactOpenCongr
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongruenceLeOpenSubgroupGL
import Definitions.hex_31.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedNatCastAdicCompletionLeOne
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalOfLevel
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClass
import Theorems.hex_e3.hex_b9.Thm_GlobalTheory_LocCompSplit_rtOf_irreducible
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_d1.hex_be.Thm_GlobalTheory_CongSplit_cong_of_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_CuspRep_LocEx_eq_zero_of_mem_nullPart
import Theorems.hex_dc.hex_41.Thm_GlobalTheory_CuspRep_LocEx_exists_irred
import Theorems.hex_e1.hex_28.Thm_GlobalTheory_CuspRep_LocEx_le_nullPart
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_CuspRep_LocEx_mem_fix
import Theorems.hex_b3.hex_bd.Thm_GlobalTheory_CuspRep_LocEx_nullPart_act
import Theorems.hex_fb.hex_03.Thm_GlobalTheory_CuspRep_LocEx_nullPart_comm
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_da.hex_5d.Thm_GlobalTheory_GLCongrCptOpen_exists_compactOpen_congr
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_a8.hex_a5.Thm_GlobalTheory_LevelForms_finiteDimensional_of_level
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_2e.hex_ed.Thm_GlobalTheory_Pst_IsPst_finiteDimensional
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1f.hex_44.Thm_GlobalTheory_SplitLocComm_commute_of_loc_eq_one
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
import Theorems.hex_68.hex_64.Thm_GlobalTheory_exists_nat_congruence_le_open_subgroup_GL
import Theorems.hex_9d.hex_ee.Thm_GlobalTheory_principalCong_inv_mul
import Theorems.hex_20.hex_fc.Thm_GlobalTheory_splitPlace_loc_congr_one
import Theorems.hex_4d.hex_3d.Thm_GlobalTheory_valued_natCast_adicCompletion_le_one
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
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.DefU.AU.hasWt_mk
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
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



set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LocCompSplit
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.LocCompSplit
theorem _root_.solution {n : ℕ} (π : NG.AutRep L n) (s : SplitPlace L)
    (e : GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L)) →* GAf L n)
    (he1 : ∀ g, TrivOutside {s.v} (e g)) (he2 : ∀ g, s.loc n (e g) = g) :
    ∃ σ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L))),
      ∃ T : σ.V →ₗ[ℂ] (GAf L n → π.W),
      Function.Injective T ∧ (∀ a, T a ∈ π.S) ∧ ∀ g a, T (σ.ρ g a) = NG.rt L n (e g) (T a) := by
  classical
  haveI : FiniteDimensional ℂ π.W := π.alg.1
  have hirrG : (rtOf π).IsIrreducible := rtOf_irreducible π
  have hlev : ∀ f : π.S, ∃ N, 0 < N ∧ ∀ κ, NG.Cong L n N κ → (rtOf π) κ f = f := by
    intro f
    obtain ⟨-, N, hN, hf⟩ := π.irrS.1.le f.2
    exact ⟨N, hN, fun κ hκ => Subtype.ext (funext fun g => hf κ hκ g)⟩
  have hcongE : ∀ (N : ℕ), 0 < N → ∀ g : GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L)),
      (∀ i j, Valued.v ((g : Matrix (Fin n) (Fin n) _) i j -
        (1 : Matrix (Fin n) (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L))) i j) ≤
          Valued.v ((N : s.v.adicCompletion (NumberField.maximalRealSubfield L)))) →
      (∀ i j, Valued.v (((g⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) i j -
        (1 : Matrix (Fin n) (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L))) i j) ≤
          Valued.v ((N : s.v.adicCompletion (NumberField.maximalRealSubfield L)))) →
      NG.Cong L n N (e g) := by
    intro N hN g h1 h2
    refine GlobalTheory.CongSplit.cong_of_loc L n s N hN (e g) (he1 g) (fun i j => ?_) (fun i j => ?_)
    · rw [he2]; exact h1 i j
    · rw [map_inv, he2]; exact h2 i j
  have hcpt : ∀ N, 0 < N → ∃ K : Subgroup (GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L))),
      IsOpen (K : Set (GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L)))) ∧ IsCompact (K : Set (GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L)))) ∧ ∀ g ∈ K, NG.Cong L n N (e g) := by
    intro N hN
    obtain ⟨K, hKo, hKc, hK⟩ := GlobalTheory.GLCongrCptOpen.exists_compactOpen_congr _ s.v n (N : s.v.adicCompletion (NumberField.maximalRealSubfield L))
      (by
        rw [← map_natCast (algebraMap (NumberField.maximalRealSubfield L)
          (s.v.adicCompletion (NumberField.maximalRealSubfield L)))]
        exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hN.ne'))
    exact ⟨K, hKo, hKc, fun g hg => hcongE N hN g (hK g hg) (hK g⁻¹ (K.inv_mem hg))⟩
  have hsm : GlobalTheory.PRep.IsSmooth ((rtOf π).comp e) := by
    intro f
    obtain ⟨N, hN, hf⟩ := hlev f
    obtain ⟨K, hKo, -, hK⟩ := hcpt N hN
    have hle : K ≤ GlobalTheory.CuspRep.LocEx.stab ((rtOf π).comp e) f := fun g hg => hf _ (hK g hg)
    exact Subgroup.isOpen_mono hle hKo
  have hcomm : ∀ (x : GAf L n) g, Commute ((e (s.loc n x))⁻¹ * x) (e g) := fun x g =>
    GlobalTheory.SplitLocComm.commute_of_loc_eq_one L n s _ _ (by rw [map_mul, map_inv, he2, inv_mul_cancel]) (he1 g)
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.irrS.2.1
  obtain ⟨v0, hv0e⟩ : ∃ v0 : π.S, v0 = ⟨φ, hφ⟩ := ⟨_, rfl⟩
  have hv0 : v0 ≠ 0 := fun h => h0 (by rw [hv0e] at h; exact congrArg Subtype.val h)
  obtain ⟨N0, hN0, hv0N⟩ := hlev v0
  obtain ⟨K0, hK0o, hK0c, hK0⟩ := hcpt N0 hN0
  have hT : ∀ (x : GAf L n) g (y : π.S),
      (rtOf π) ((e (s.loc n x))⁻¹ * x) (((rtOf π).comp e) g y) = ((rtOf π).comp e) g ((rtOf π) ((e (s.loc n x))⁻¹ * x) y) := fun x g y => by
    show (rtOf π) _ ((rtOf π) (e g) y) = (rtOf π) (e g) ((rtOf π) _ y)
    rw [← Module.End.mul_apply, ← map_mul, (hcomm x g).eq, map_mul, Module.End.mul_apply]
  have hnull : ∀ x, ∀ y ∈ GlobalTheory.CuspRep.LocEx.nullPart ((rtOf π).comp e) K0, (rtOf π) x y ∈ GlobalTheory.CuspRep.LocEx.nullPart ((rtOf π).comp e) K0 := by
    intro x y hy
    have h1 := GlobalTheory.CuspRep.LocEx.nullPart_act ((rtOf π).comp e) K0 (s.loc n x)
      (GlobalTheory.CuspRep.LocEx.nullPart_comm ((rtOf π).comp e) K0 ((rtOf π) ((e (s.loc n x))⁻¹ * x)) (hT x) hy)
    have e1 : (rtOf π) x y = ((rtOf π).comp e) (s.loc n x) ((rtOf π) ((e (s.loc n x))⁻¹ * x) y) := by
      show _ = (rtOf π) (e (s.loc n x)) _
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    rw [e1]
    exact h1
  have hv0K : v0 ∈ GlobalTheory.PRep.fixed ((rtOf π).comp e) K0 := GlobalTheory.CuspRep.LocEx.mem_fix.2 fun k hk => hv0N _ (hK0 k hk)
  have h2 : ∀ W : Submodule ℂ π.S, (∀ g, ∀ v ∈ W, ((rtOf π).comp e) g v ∈ W) → W ⊓ GlobalTheory.PRep.fixed ((rtOf π).comp e) K0 = ⊥ → W = ⊥ := by
    intro W hW h
    rcases ((GlobalTheory.CuspRep.isIrreducible_iff _).1 hirrG).2 (GlobalTheory.CuspRep.LocEx.nullPart ((rtOf π).comp e) K0) hnull with h1 | h1
    · exact le_bot_iff.1 (h1 ▸ GlobalTheory.CuspRep.LocEx.le_nullPart hsm hK0c W hW h)
    · exact absurd (GlobalTheory.CuspRep.LocEx.eq_zero_of_mem_nullPart hsm hK0c hv0K (h1 ▸ Submodule.mem_top)) hv0
  obtain ⟨U, hUe⟩ : ∃ U : Submodule ℂ π.S, U = ⨅ (κ : GAf L n) (_ : NG.Cong L n N0 κ ∧ s.loc n κ = 1),
      LinearMap.ker ((rtOf π) κ - 1) := ⟨_, rfl⟩
  have hmemU : ∀ f, f ∈ U ↔ ∀ κ, NG.Cong L n N0 κ → s.loc n κ = 1 → (rtOf π) κ f = f := by
    intro f
    simp only [hUe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact ⟨fun h κ h1 h2 => h κ ⟨h1, h2⟩, fun h κ hκ => h κ hκ.1 hκ.2⟩
  have hU : ∀ g, ∀ f ∈ U, ((rtOf π).comp e) g f ∈ U := by
    intro g f hf
    rw [hmemU] at hf ⊢
    intro κ h1 h2
    have hc : Commute κ (e g) := GlobalTheory.SplitLocComm.commute_of_loc_eq_one L n s κ (e g) h2 (he1 g)
    show (rtOf π) κ ((rtOf π) (e g) f) = (rtOf π) (e g) f
    rw [← Module.End.mul_apply, ← map_mul, hc.eq, map_mul, Module.End.mul_apply, hf κ h1 h2]
  have hU0 : U ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨v0, (hmemU v0).2 fun κ h1 _ => hv0N κ h1, hv0⟩
  have hfin : ∀ K' : Subgroup (GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L))),
      IsOpen (K' : Set (GL (Fin n) (s.v.adicCompletion (NumberField.maximalRealSubfield L)))) → FiniteDimensional ℂ ↥(U ⊓ GlobalTheory.PRep.fixed ((rtOf π).comp e) K') := by
    intro K' hK'
    obtain ⟨M, hM, hMK⟩ := GlobalTheory.exists_nat_congruence_le_open_subgroup_GL _ s.v n K' hK'
    have hN' : 0 < N0 * M := Nat.mul_pos hN0 hM
    have hvM : Valued.v (((N0 * M : ℕ) : s.v.adicCompletion (NumberField.maximalRealSubfield L))) ≤
        Valued.v ((M : s.v.adicCompletion (NumberField.maximalRealSubfield L))) := by
      rw [Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_left' (GlobalTheory.valued_natCast_adicCompletion_le_one _ s.v N0)
    have hvN : Valued.v (((N0 * M : ℕ) : s.v.adicCompletion (NumberField.maximalRealSubfield L))) ≤
        Valued.v ((N0 : s.v.adicCompletion (NumberField.maximalRealSubfield L))) := by
      rw [Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right' (GlobalTheory.valued_natCast_adicCompletion_le_one _ s.v M)
    have hcong1 : NG.Cong L n (N0 * M) 1 := by
      refine ⟨(Umax L n).one_mem, fun i j => ⟨0, Subring.zero_mem _, ?_⟩⟩
      simp
    have hkey : ∀ f ∈ U ⊓ GlobalTheory.PRep.fixed ((rtOf π).comp e) K', ∀ κ, NG.Cong L n (N0 * M) κ → (rtOf π) κ f = f := by
      intro f hf κ hκ
      obtain ⟨hfU, hfK⟩ := Submodule.mem_inf.1 hf
      have hκinv : NG.Cong L n (N0 * M) κ⁻¹ := by
        simpa using GlobalTheory.principalCong_inv_mul L n (N0 * M) κ 1 hκ hcong1
      have hl1 := GlobalTheory.splitPlace_loc_congr_one L n s (N0 * M) κ hκ
      have hl2 := GlobalTheory.splitPlace_loc_congr_one L n s (N0 * M) κ⁻¹ hκinv
      have hlK : s.loc n κ ∈ K' := hMK _ (fun i j => (hl1 i j).trans hvM)
        (fun i j => by rw [← map_inv]; exact (hl2 i j).trans hvM)
      have hce : NG.Cong L n N0 (e (s.loc n κ)) := hcongE N0 hN0 _ (fun i j => (hl1 i j).trans hvN)
        (fun i j => by rw [← map_inv]; exact (hl2 i j).trans hvN)
      have hκ0 : NG.Cong L n N0 ((e (s.loc n κ))⁻¹ * κ) := GlobalTheory.principalCong_inv_mul L n N0 _ _ hce (NG.Cong.of_mul_left L n hκ)
      have hl0 : s.loc n ((e (s.loc n κ))⁻¹ * κ) = 1 := by rw [map_mul, map_inv, he2, inv_mul_cancel]
      have e1 : (rtOf π) κ f = (rtOf π) (e (s.loc n κ)) ((rtOf π) ((e (s.loc n κ))⁻¹ * κ) f) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      rw [e1, (hmemU f).1 hfU _ hκ0 hl0]
      exact GlobalTheory.CuspRep.LocEx.mem_fix.1 hfK _ hlK
    have hfd := GlobalTheory.LevelForms.finiteDimensional_of_level L n π.ρ (N0 * M) hN' ((U ⊓ GlobalTheory.PRep.fixed ((rtOf π).comp e) K').map π.S.subtype) (by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨π.irrS.1.le f.2, fun κ hκ => congrArg Subtype.val (hkey f hf κ hκ)⟩)
    exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective _ π.S.injective_subtype _).symm
  obtain ⟨σ, ⟨f, hf0, hf⟩, hadm⟩ := GlobalTheory.CuspRep.LocEx.exists_irred hsm hK0o h2 U hU hU0 hfin
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    rcases ((GlobalTheory.CuspRep.isIrreducible_iff σ.ρ).1 σ.irred).2 (LinearMap.ker f) (fun g v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hf, hv, map_zero]) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.1 h) hf0
  refine ⟨⟨σ.V, σ.ρ, hadm.1, σ.irred⟩, π.S.subtype ∘ₗ f, π.S.injective_subtype.comp hinj, fun a => (f a).2,
    fun g a => ?_⟩
  show ((f (σ.ρ g a) : π.S) : GAf L n → π.W) = _
  rw [hf]
  rfl
end GlobalTheory.LocCompSplit
