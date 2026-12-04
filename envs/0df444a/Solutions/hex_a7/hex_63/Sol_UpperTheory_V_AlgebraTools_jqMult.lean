-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.jqMult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:06:32.945317+00:00
-- url     : https://prove2.me/submissions/9e735c2e-24f8-4dc5-8278-05c954637ec0

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqMult
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_68.hex_95.Thm_GlobalTheory_InertSupp_unipRad_eq_unipOf
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_9a.hex_53.Thm_GlobalTheory_IwahoriInj_twKer_mono
import Theorems.hex_f8.hex_12.Thm_GlobalTheory_JacquetExact_exists_finset_of_mem_twKer
import Theorems.hex_fe.hex_f9.Thm_GlobalTheory_JacquetExact_mem_twKer_of_compact
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_SmGL_det_parab
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_SmGL_relDeltaHalf_apply
import Theorems.hex_59.hex_19.Thm_GlobalTheory_SmGL_relJac_mk
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_ee.hex_1f.Thm_GlobalTheory_UnipCompact_exists_compact_subgroup
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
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
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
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
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step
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
namespace UpperTheory.V.AlgebraTools.JqMult
section Lin
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
private theorem Tri.sq {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {N : ℕ} {χ : Fin N → G →* ℂˣ}
    (h : Tri ρ χ) (hs : IsSubquotient σ ρ) : Tri σ χ := by
  obtain ⟨S, h1, h2, h3, h4⟩ := h
  obtain ⟨U, f, hf⟩ := hs
  refine ⟨fun i => ((S i).comap U.toSubmodule.subtype).map f.toLinearMap,
    fun i j hij => Submodule.map_mono (Submodule.comap_mono (h1 hij)), ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · simp [h2]
  · simp only [h3, Submodule.comap_top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 hf
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases (h4 t).1 _ hx _ hy with h | ⟨a, h⟩
    · exact Or.inl ⟨y, h, rfl⟩
    · exact Or.inr ⟨a, x - a • y, h, by simp⟩
  · rintro g _ ⟨x, hx, rfl⟩
    refine ⟨U.toRepresentation g x - (χ t g : ℂ) • x, (h4 t).2 g _ hx, ?_⟩
    rw [map_sub, map_smul]
    congr 1
    exact f.isIntertwining _ _ g x
private theorem bound {N : ℕ} (S : Fin (N + 1) → Submodule ℂ V) (h1 : Monotone S) (h2 : S 0 = ⊥)
    (h4 : ∀ t : Fin N, ∀ x ∈ S t.succ, ∀ y ∈ S t.succ, y ∈ S t.castSucc ∨ ∃ a : ℂ, x - a • y ∈ S t.castSucc)
    (E : Submodule ℂ V) (p : Fin N → Prop) [DecidablePred p]
    (hp : ∀ t, ¬ p t → E ⊓ S t.succ ≤ S t.castSucc) (i : Fin (N + 1)) :
    FiniteDimensional ℂ (E ⊓ S i : Submodule ℂ V) ∧ Module.finrank ℂ (E ⊓ S i : Submodule ℂ V) ≤
      (Finset.univ.filter fun t : Fin N => t.val < i.val ∧ p t).card := by
  induction i using Fin.induction with
  | zero => rw [h2, inf_bot_eq]; exact ⟨inferInstance, by simp⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hsub : (Finset.univ.filter fun s : Fin N => s.val < t.castSucc.val ∧ p s) ⊆
        (Finset.univ.filter fun s : Fin N => s.val < t.succ.val ∧ p s) := by
      intro s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
      exact fun h => ⟨by omega, h.2⟩
    by_cases hle : E ⊓ S t.succ ≤ S t.castSucc
    · have : E ⊓ S t.succ = E ⊓ S t.castSucc :=
        le_antisymm (le_inf inf_le_left hle) (inf_le_inf_left _ (h1 t.castSucc_le_succ))
      rw [this]
      exact ⟨ih1, ih2.trans (Finset.card_le_card hsub)⟩
    · have hpt : p t := by_contra fun h => hle (hp t h)
      obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 hle
      have hle2 : E ⊓ S t.succ ≤ (E ⊓ S t.castSucc) ⊔ Submodule.span ℂ {y} := by
        intro x hx
        obtain ⟨a, ha⟩ := (h4 t x hx.2 y hy.2).resolve_left hy'
        have : x = (x - a • y) + a • y := by simp
        rw [this]
        exact Submodule.add_mem_sup ⟨sub_mem hx.1 (E.smul_mem a hy.1), ha⟩
          (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self y))
      refine ⟨Submodule.finiteDimensional_of_le hle2, (Submodule.finrank_mono hle2).trans ?_⟩
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      have h5 : Module.finrank ℂ (Submodule.span ℂ {y}) ≤ 1 := by
        simpa using finrank_span_le_card (R := ℂ) ({y} : Set V)
      have h6 := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2 ⟨t, by simp [hpt], by simp⟩)
      omega
private theorem Tri.fin {ρ : Representation ℂ G V} {N : ℕ} {χ : Fin N → G →* ℂˣ} (h : Tri ρ χ) :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ N := by
  obtain ⟨S, h1, h2, h3, h4⟩ := h
  have := bound S h1 h2 (fun t => (h4 t).1) ⊤ (fun _ => True) (fun t h => (h trivial).elim) (Fin.last N)
  rw [h3, inf_top_eq] at this
  obtain ⟨a, b⟩ := this
  refine ⟨Module.Finite.equiv Submodule.topEquiv, ?_⟩
  rw [finrank_top] at b
  exact b.trans ((Finset.card_le_univ _).trans (by simp))
private theorem Tri.eig {ρ : Representation ℂ G V} {N : ℕ} {χ : Fin N → G →* ℂˣ} (h : Tri ρ χ) (μ : G →* ℂˣ) :
    Module.finrank ℂ (⨅ t, Module.End.maxGenEigenspace (ρ t) (μ t : ℂ) : Submodule ℂ V) ≤
      Nat.card {t // μ = χ t} := by
  classical
  obtain ⟨S, h1, h2, h3, h4⟩ := h
  have := (bound S h1 h2 (fun t => (h4 t).1) (⨅ t, Module.End.maxGenEigenspace (ρ t) (μ t : ℂ))
    (fun t => μ = χ t) (fun t h => ?_) (Fin.last N)).2
  · rw [h3, inf_top_eq] at this
    refine this.trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_le_card fun s => by simp
  · obtain ⟨g, hg⟩ : ∃ g, μ g ≠ χ t g := by
      by_contra! hh
      exact h (MonoidHom.ext hh)
    rintro x ⟨hx, hx'⟩
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 hx g)
    have key : ∀ (m : ℕ), ∀ x ∈ S t.succ, ((ρ g - (μ g : ℂ) • (1 : Module.End ℂ V)) ^ m) x -
        ((χ t g : ℂ) - μ g) ^ m • x ∈ S t.castSucc := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro x hx
        have a1 := (h4 t).2 g x hx
        have a2 : (ρ g - (μ g : ℂ) • (1 : Module.End ℂ V)) x ∈ S t.succ := by
          have := add_mem (h1 t.castSucc_le_succ a1) ((S t.succ).smul_mem ((χ t g : ℂ) - μ g) hx)
          convert this using 1
          simp [sub_smul]
        have := add_mem (ih _ a2) ((S t.castSucc).smul_mem (((χ t g : ℂ) - μ g) ^ m) a1)
        convert this using 1
        rw [pow_succ, Module.End.mul_apply]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        module
    have h5 := key m x hx'
    rw [hm, zero_sub, neg_mem_iff] at h5
    refine (Submodule.smul_mem_iff _ (pow_ne_zero m (sub_ne_zero.2 fun h => hg (Units.ext h.symm)))).1 h5
end Lin
section Cell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem deltaHalf_one {α : Type} [Fintype α] [LinearOrder α] {c : α → Type} [∀ a, Fintype (c a)]
    [∀ a, DecidableEq (c a)] (a : α) (ha : ∀ b, b ≠ a → IsEmpty (c b)) (g : Levi k c) : deltaHalf k c g = 1 := by
  have h2 : modExp c a = 0 := by
    unfold modExp
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · intro b hb
      have := ha b (Finset.mem_filter.1 hb).2.ne
      simp
    · intro b hb
      have := ha b (Finset.mem_filter.1 hb).2.ne'
      simp
  rw [deltaHalf_apply]
  refine Finset.prod_eq_one fun b _ => ?_
  by_cases hb : b = a
  · subst hb
    simp [h2]
  · have := ha b hb
    rw [Subsingleton.elim (g b) 1, map_one, map_one]
private theorem row {n : ℕ} {c : Fin n → Fin n → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
    (w : Equiv.Perm (Fin n)) (hw : ∀ i j, i ≠ w j → IsEmpty (c i j))
    (f : ∀ i, (Σ j, c i j) ≃ Unit) (ψ : Fin n → kˣ →* ℂˣ)
    (ρ : Representation ℂ (Levi k fun _ : Fin n => Unit) ℂ)
    (hρ : ∀ t v, ρ t v = (torusChar ψ ((leviTorus k (Fin n)).symm t) : ℂ) * v)
    (p : ∀ i, Levi k (c i)) (y : Jacquet ρ (relUnip k f)) :
    relJac f ρ p y = ((∏ j, ψ (w j) (GeneralLinearGroup.det (p (w j) j)) : ℂˣ) : ℂ) • y := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have d2 : relDeltaHalf k c p = 1 := by
    rw [relDeltaHalf_apply]
    exact Finset.prod_eq_one fun i _ => deltaHalf_one (w.symm i) (fun j hj => hw i j fun h => hj (by simp [h])) _
  have e : torusChar ψ ((leviTorus k (Fin n)).symm (relEmb k f p)) =
      ∏ j, ψ (w j) (GeneralLinearGroup.det (p (w j) j)) := by
    rw [torusChar_apply, ← Equiv.prod_comp w]
    refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
    refine (det_leviEmb k (f (w j)) (p (w j))).trans (Finset.prod_eq_single j (fun i _ hi => ?_) (by simp))
    have := hw (w j) i (fun h => hi (w.injective h).symm)
    rw [Subsingleton.elim (p (w j) i) 1, map_one]
  rw [relJac_mk, d2, inv_one, Units.val_one, one_smul, hρ, e, ← smul_eq_mul, Submodule.Quotient.mk_smul]
private theorem col {n : ℕ} {c : Fin n → Fin n → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
    (w : Fin n → Fin n) (hw : ∀ j i, i ≠ w j → IsEmpty (c j i))
    (g : ∀ j, (Σ i, c j i) ≃ Unit) (ψ : Fin n → kˣ →* ℂˣ) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (τ : Representation ℂ (∀ j, Levi k (c j)) Y)
    (hτ : ∀ p y, τ p y = ((∏ j, ψ j (GeneralLinearGroup.det (p j (w j))) : ℂˣ) : ℂ) • y)
    (hY : ∀ x y : Y, y = 0 ∨ ∃ a : ℂ, x = a • y) :
    (∀ t x, relInd (m := fun _ => Unit) g τ t x = (torusChar ψ ((leviTorus k (Fin n)).symm t) : ℂ) • x) ∧
      ∀ x y : smoothPart (ind (relParab k g) ((twist τ (relDeltaHalf k c)).comp (relProj k g))),
        y = 0 ∨ ∃ a : ℂ, x = a • y := by
  have hP : ∀ t : Levi k (fun _ : Fin n => Unit), t ∈ relParab k g := fun t j _ =>
    mem_parab.2 fun a b h => absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl _)
  have law : ∀ (x : smoothPart (ind (relParab k g) ((twist τ (relDeltaHalf k c)).comp (relProj k g)))) t s,
      x.1.1 (t * s) = (torusChar ψ ((leviTorus k (Fin n)).symm t) : ℂ) • x.1.1 s := by
    intro x t s
    refine (x.1.2 ⟨t, hP t⟩ s).trans ?_
    generalize x.1.1 s = y
    have d1 : relDeltaHalf k c (relProj k g ⟨t, hP t⟩) = 1 := by
      rw [relDeltaHalf_apply]
      exact Finset.prod_eq_one fun j _ => deltaHalf_one (w j) (fun i hi => hw j i hi) _
    have e : ∏ j, ψ j (GeneralLinearGroup.det (relProj k g ⟨t, hP t⟩ j (w j))) =
        torusChar ψ ((leviTorus k (Fin n)).symm t) := by
      rw [torusChar_apply]
      refine Finset.prod_congr rfl fun j _ => congrArg _ (Eq.symm ?_)
      refine (det_parab k (g j) ⟨t j, hP t j trivial⟩).trans
        (Finset.prod_eq_single (w j) (fun i _ hi => ?_) (by simp))
      have := hw j i hi
      rw [Subsingleton.elim (leviProj k (g j) _ i) 1, map_one]
    rw [MonoidHom.comp_apply, twist_apply, d1, hτ, e, Units.val_one, one_smul]
  refine ⟨fun t x => Subtype.ext (Subtype.ext (funext fun s => ?_)), fun x y => ?_⟩
  · show x.1.1 (s * t) = (torusChar ψ ((leviTorus k (Fin n)).symm t) : ℂ) • x.1.1 s
    have : s * t = t * s := by
      apply (leviTorus k (Fin n)).symm.injective
      rw [map_mul, map_mul, mul_comm]
    rw [this, law]
  · have h1 := fun s => law x s 1
    have h2 := fun s => law y s 1
    simp only [mul_one] at h1 h2
    rcases hY (x.1.1 1) (y.1.1 1) with h | ⟨a, h⟩
    · refine Or.inl (Subtype.ext (Subtype.ext (funext fun s => ?_)))
      have := h2 s
      rw [h, smul_zero] at this
      exact this
    · refine Or.inr ⟨a, Subtype.ext (Subtype.ext (funext fun s => ?_))⟩
      show x.1.1 s = a • y.1.1 s
      rw [h1 s, h2 s, h, smul_comm]
private theorem quot_line (U : Submodule ℂ ℂ) (x y : ℂ ⧸ U) : y = 0 ∨ ∃ a : ℂ, x = a • y := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  by_cases h0 : v = 0
  · exact Or.inl (by rw [h0, Submodule.Quotient.mk_zero])
  · exact Or.inr ⟨u / v, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, div_mul_cancel₀ _ h0]⟩
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
private theorem step {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {S T : Subrepresentation ρ} (φ : (subQuot S T).Equiv σ)
    (χ : G →* ℂˣ) (c1 : ∀ t x, σ t x = (χ t : ℂ) • x) (c2 : ∀ x y : W, y = 0 ∨ ∃ a : ℂ, x = a • y) :
    (∀ x ∈ S.toSubmodule, ∀ y ∈ S.toSubmodule, y ∈ T.toSubmodule ∨ ∃ a : ℂ, x - a • y ∈ T.toSubmodule) ∧
      ∀ g, ∀ x ∈ S.toSubmodule, ρ g x - (χ g : ℂ) • x ∈ T.toSubmodule := by
  have key : ∀ x : S.toSubmodule, φ (Submodule.Quotient.mk x) = 0 → x.1 ∈ T.toSubmodule :=
    fun x hx => (Submodule.Quotient.mk_eq_zero (T.toSubmodule.comap S.toSubmodule.subtype)).1 (φ.injective (hx.trans (map_zero φ).symm))
  refine ⟨fun x hx y hy => ?_, fun g x hx => ?_⟩
  · rcases c2 (φ (Submodule.Quotient.mk ⟨x, hx⟩)) (φ (Submodule.Quotient.mk ⟨y, hy⟩)) with h | ⟨a, h⟩
    · exact Or.inl (key _ h)
    · refine Or.inr ⟨a, key (⟨x, hx⟩ - a • ⟨y, hy⟩) ?_⟩
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_smul, h, sub_self]
  · refine key (S.toRepresentation g ⟨x, hx⟩ - (χ g : ℂ) • ⟨x, hx⟩) ?_
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_smul, sub_eq_zero]
    exact (φ.toIntertwiningMap.isIntertwining _ _ g (Submodule.Quotient.mk ⟨x, hx⟩)).trans (c1 g _)
private theorem cell {n : ℕ} {c : Fin n → Fin n → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
    (w : Equiv.Perm (Fin n)) (hw : ∀ i j, i ≠ w j → IsEmpty (c i j))
    (f : ∀ i, (Σ j, c i j) ≃ Unit) (g : ∀ j, (Σ i, c i j) ≃ Unit) (ψ : Fin n → kˣ →* ℂˣ)
    (ρ : Representation ℂ (Levi k fun _ : Fin n => Unit) ℂ)
    (hρ : ∀ t v, ρ t v = (torusChar ψ ((leviTorus k (Fin n)).symm t) : ℂ) * v)
    {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Levi k fun _ : Fin n => Unit) V}
    {S T : Subrepresentation π}
    (φ : (subQuot S T).Equiv (cellFunctor (m := fun _ => Unit) (m' := fun _ => Unit) f g ρ)) :
    (∀ x ∈ S.toSubmodule, ∀ y ∈ S.toSubmodule, y ∈ T.toSubmodule ∨ ∃ a : ℂ, x - a • y ∈ T.toSubmodule) ∧
      ∀ t, ∀ x ∈ S.toSubmodule, π t x - (((torusChar (ψ ∘ w)).comp (leviTorus k (Fin n)).symm.toMonoidHom) t : ℂ) • x ∈
        T.toSubmodule := by
  have h := col (k := k) (c := fun j i => c i j) w (fun j i => hw i j) g (ψ ∘ w)
    ((relJac (m := fun _ => Unit) f ρ).comp (swapBlocks k c))
    (fun p y => row w hw f ψ ρ hρ (swapBlocks k c p) y) (quot_line _)
  exact step φ _ h.1 h.2
private theorem exists_perm {n : ℕ} (b : SizeMatrix (fun _ : Fin n => Unit) (fun _ : Fin n => Unit)) :
    ∃ w : Equiv.Perm (Fin n), ∀ i j, b.1 i j = if i = w j then 1 else 0 := by
  have col : ∀ j, ∃ i, ∀ i', b.1 i' j = if i' = i then 1 else 0 := fun j => by
    have hsum : ∑ i, b.1 i j = 1 := by simpa using b.2.2 j
    obtain ⟨i, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => b.1 i j) (Finset.mem_univ i)
    refine ⟨i, fun i' => ?_⟩
    split_ifs with h
    · subst h; simp only at hsplit; omega
    · have h0 : ∑ i ∈ Finset.univ.erase i, b.1 i j = 0 := by simp only at hsplit; omega
      exact Finset.sum_eq_zero_iff.1 h0 i' (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
  choose w hw using col
  have hs : Function.Surjective w := fun i => by
    have hsum : ∑ j, b.1 i j = 1 := by simpa using b.2.1 i
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    refine ⟨j, by_contra fun h => hj ?_⟩
    rw [hw, if_neg (Ne.symm h)]
  exact ⟨Equiv.ofBijective w ⟨Finite.injective_iff_surjective.2 hs, hs⟩, fun i j => hw j i⟩
private theorem tri_prin (hG : JacquetOfInducedFiltration k) {n : ℕ} {ψ : Fin n → kˣ →* ℂˣ}
    (hψ : ∀ i, IsSmoothChar (ψ i)) : ∃ (N : ℕ) (w : Fin N → Equiv.Perm (Fin n)), Function.Injective w ∧
      Tri (jac (points (Fin n)) (prinSeries ψ))
        fun t => (torusChar (ψ ∘ w t)).comp (leviTorus k (Fin n)).symm.toMonoidHom := by
  obtain ⟨N, b, hb⟩ := hG (Fin n) (Fin n) (Fin n) (fun _ => Unit) (fun _ => Unit) (points _) (points _)
  have hs : IsSmoothChar (torusChar ψ) := by
    unfold torusChar
    refine Finset.prod_induction _ IsSmoothChar (fun _ _ => IsSmoothChar.mul) isSmoothChar_one fun a _ => ?_
    exact (hψ a).comp _ (continuous_apply a)
  obtain ⟨S, h1, h2, h3, h4⟩ := hb ℂ ((ofChar (torusChar ψ)).comp (leviTorus k (Fin n)).symm.toMonoidHom)
    (isSmooth_comp ((isSmooth_ofChar_iff _).2 hs) _ (continuous_pi fun i =>
      continuous_glDet.comp (continuous_apply i)))
  choose w hw using exists_perm (n := n)
  refine ⟨N, fun t => w (b t), fun s t h => b.injective (Subtype.ext (funext fun i => funext fun j => ?_)),
    fun i => (S i).toSubmodule, fun i j hij => h1 hij, by simp only [h2]; rfl, by simp only [h3]; rfl, fun t => ?_⟩
  · rw [hw, hw]
    simp only at h
    rw [h]
  · obtain ⟨φ⟩ := h4 t (b t).nonempty_rows.some (b t).nonempty_cols.some
    have he : ∀ i j, i ≠ w (b t) j → IsEmpty (Fin ((b t).1 i j)) := fun i j h => by
      rw [hw, if_neg h]; infer_instance
    exact cell (w (b t)) he _ _ ψ _ (fun t v => ofChar_apply _ _ _) φ
private theorem sq_jac {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GL (Fin n) k) V} {τ : Representation ℂ (GL (Fin n) k) W} (hτ : IsSmooth τ)
    (h : IsSubquotient π τ) : IsSubquotient (jac (points (Fin n)) π) (jac (points (Fin n)) τ) := by
  obtain ⟨S, f, hf⟩ := h
  let ι : S.toRepresentation.IntertwiningMap τ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  refine (IsSubquotient.of_surjective (jacMap _ f) fun y => ?_).trans (.of_injective (jacMap _ ι) ?_)
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨v, rfl⟩ := hf w
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : ι v ∈ twKer τ (unipRad k (points (Fin n))) 1 := (Submodule.Quotient.mk_eq_zero _).1 hx
    have hN := GlobalTheory.InertSupp.unipRad_eq_unipOf k (e := points (Fin n))
      (c := fun i => ((blk (points (Fin n)) i).val : ℤ)) fun i j => by simp
    obtain ⟨T, hT, h2⟩ := GlobalTheory.JacquetExact.exists_finset_of_mem_twKer h1
    obtain ⟨H, hle, hH, hSH⟩ := GlobalTheory.UnipCompact.exists_compact_subgroup k _ _ T (hN ▸ hT)
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact GlobalTheory.IwahoriInj.twKer_mono (hle.trans hN.ge)
      (GlobalTheory.JacquetExact.mem_twKer_of_compact hτ ι Subtype.val_injective hH (h2 H hSH))
private theorem tri_jacB (hG : JacquetOfInducedFiltration k) {n : ℕ} {ψ : Fin n → kˣ →* ℂˣ}
    (hψ : ∀ i, IsSmoothChar (ψ i)) {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) k) V}
    (h : IsSubquotient π (prinSeries ψ)) : ∃ (N : ℕ) (w : Fin N → Equiv.Perm (Fin n)), Function.Injective w ∧
      Tri (jacB π) fun t => torusChar (ψ ∘ w t) := by
  obtain ⟨N, w, hw, hT⟩ := tri_prin hG hψ
  obtain ⟨S, h1, h2, h3, h4⟩ := hT.sq (sq_jac (isSmooth_parInd _ _) h)
  refine ⟨N, w, hw, S, h1, h2, h3, fun t => ⟨(h4 t).1, fun g x hx => ?_⟩⟩
  have := (h4 t).2 (leviTorus k (Fin n) g) x hx
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  exact this
end Cell
end UpperTheory.V.AlgebraTools.JqMult
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools GlobalTheory.PRep
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (ψ : Fin n → kˣ →* ℂˣ), IsSmooth π → (∀ i, IsSmoothChar (ψ i)) → IsSubquotient π (prinSeries ψ) → FiniteDimensional ℂ (Jacquet π (unipB k (Fin n))) ∧ Module.finrank ℂ (Jacquet π (unipB k (Fin n))) ≤ n.factorial ∧ ∀ μ : (Fin n → kˣ) →* ℂˣ, Module.finrank ℂ (⨅ t, Module.End.maxGenEigenspace (jacB π t) (μ t : ℂ) : Submodule ℂ (Jacquet π (unipB k (Fin n)))) ≤ Nat.card {w : Equiv.Perm (Fin n) // μ = torusChar (ψ ∘ w)} := by
  intro hG _ k _ _ _ _ n V _ _ π ψ _ hψ h
  obtain ⟨N, w, hw, hT⟩ := JqMult.tri_jacB (hG k).1 hψ h
  refine ⟨hT.fin.1, hT.fin.2.trans ?_, fun μ => (hT.eig μ).trans ?_⟩
  · simpa [Fintype.card_perm] using Fintype.card_le_of_injective w hw
  · exact Nat.card_le_card_of_injective (fun t => ⟨w t.1, t.2⟩)
      fun s t h => Subtype.ext (hw (congrArg Subtype.val h))
end UpperTheory.V.AlgebraTools
