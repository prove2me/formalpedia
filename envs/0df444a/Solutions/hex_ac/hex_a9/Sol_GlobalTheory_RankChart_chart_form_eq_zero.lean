-- Prove2me | solution 1 for GlobalTheory.RankChart.chart_form_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:06:18.937152+00:00
-- url     : https://prove2.me/submissions/8ad99e07-fd80-404a-aa00-303ea68057cd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_fb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartStackDecompositionStatement
import Definitions.hex_81.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartBoundedCoefficientsStatement
import Definitions.hex_c4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartShearInvarianceStatement
import Definitions.hex_a0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentationStatement
import Definitions.hex_07.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearFullRankVanishesStatement
import Definitions.hex_25.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContrBilinear
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBoxVanishes
import Theorems.hex_a2.hex_92.Thm_P2M_GlobalTheory_RankChart_toRows__mul_right_e91262e20513
import Theorems.hex_83.hex_db.Thm_P2M_GlobalTheory_RankChart_toRows__mul_right_7efe4a574b19
import Theorems.hex_a9.hex_75.Thm_GlobalTheory_RankChart_shear_mul_right
import Theorems.hex_8d.hex_00.Thm_GlobalTheory_RankChart_rank_shear_le
import Theorems.hex_cb.hex_4d.Thm_GlobalTheory_RankChart_eq_of_mul_eq_of_minor
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_RankChart_rank_eq_of_minor
import Theorems.hex_98.hex_2a.Thm_GlobalTheory_RankChart_continuous_stack
import Theorems.hex_56.hex_0e.Thm_P2M_GlobalTheory_RankChart_continuous_toRows__fun_ca80252500a4
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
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
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_43.hex_6b.Thm_GlobalTheory_CtTyp_coe_twAbs
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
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
import Theorems.hex_c7.hex_f8.Thm_GlobalTheory_FullRankCoinv_continuous_stack
import Theorems.hex_f7.hex_a7.Thm_GlobalTheory_FullRankLocalForm_key
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_08.hex_8d.Thm_GlobalTheory_LocFlat_CFac_mulLC_apply
import Theorems.hex_0b.hex_ac.Thm_GlobalTheory_LocFlat_ContrBil_comp_mem_SB
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_96.hex_fb.Thm_GlobalTheory_LocMod_Inhab_finite_box
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_a7.hex_75.Thm_GlobalTheory_Orb_comp_mem_SB
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_44.hex_a4.Thm_GlobalTheory_RankChart_omB_shearGL
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_RankChart_shear_stack
import Theorems.hex_4f.hex_55.Thm_GlobalTheory_RankChart_submatrix_inl_eq
import Theorems.hex_df.hex_d6.Thm_GlobalTheory_RankChart_sum_ite_out
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_d6.hex_0f.Thm_GlobalTheory_SplitFlip_comp_mul_mem_SB
import Theorems.hex_2a.hex_b8.Thm_GlobalTheory_SplitFlip_omB_mem_SB
import Theorems.hex_d5.hex_c1.Thm_GlobalTheory_T_full_rank_box_indicator_representation
import Theorems.hex_e1.hex_11.Thm_GlobalTheory_T_invariant_bilinear_full_rank_vanishes
import Theorems.hex_db.hex_c7.Thm_GlobalTheory_T_rank_chart_bounded_coefficients
import Theorems.hex_9b.hex_ab.Thm_GlobalTheory_T_rank_chart_shear_invariance
import Theorems.hex_a8.hex_fe.Thm_GlobalTheory_T_rank_chart_stack_decomposition
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_1b.hex_88.Thm_P2M_GlobalTheory_RankChart_toRows__dil_a78c4f6a5c7f
import Theorems.hex_ef.hex_9e.Thm_P2M_GlobalTheory_RankChart_toRows__shear_d5dffcf9ff0a
import Theorems.hex_37.hex_90.Thm_P2M_GlobalTheory_RankChart_toRows__stack_b71dac95216e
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.CtTyp.coe_twAbs
attribute [local simp] GlobalTheory.CuspBlock.glCast_rfl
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
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocFlat.CFac.mulLC_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] P2M_GlobalTheory_RankChart_toRows__dil_a78c4f6a5c7f
attribute [local simp] P2M_GlobalTheory_RankChart_toRows__shear_d5dffcf9ff0a
attribute [local simp] P2M_GlobalTheory_RankChart_toRows__stack_b71dac95216e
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
open GlobalTheory GlobalTheory.RankChart
open GlobalTheory.SplitFlip GlobalTheory.LocMod.Inhab ValuativeRel Matrix
namespace GlobalTheory.RankChart
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n ρ d : ℕ) (T : Type) [Fintype T] [DecidableEq T] (ν : kˣ →* ℂˣ) (ϖ : kˣ), n < d → ρ < n → GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν → (∀ m : ℕ, 0 < m → ∀ r : ℝ, ((ν ϖ : ℂ)) ^ m ≠ (r : ℂ)) →
    ∀ Bf : fullRk k n d →ₗ[ℂ] SB (Matrix (Fin ρ ⊕ T) (Fin d) k) →ₗ⋆[ℂ] ℂ,
      (∀ (g : GL (Fin n) k) (Ψ₁ Ψ₁' : fullRk k n d) (Ψ₂ : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)), Ψ₁'.1 = lact ν g Ψ₁.1 → Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂) →
      (∀ h : GL (Fin d) k, ∃ m : ℝ, 0 < m ∧ ∀ (Ψ₁ Ψ₁' : fullRk k n d) (Ψ₂ Ψ₂' : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)),
        Ψ₁'.1 = (fun Y => Ψ₁.1 (Y * h.1)) → Ψ₂'.1 = (fun Y => Ψ₂.1 (Y * h.1)) → (m : ℂ) * Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) →
      (∀ (Ψ₁ : fullRk k n d) (Ψ₂ : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)),
        (∀ Y : Matrix (Fin ρ ⊕ T) (Fin d) k, Y.rank ≤ ρ → Ψ₂.1 Y = 0) → Bf Ψ₁ Ψ₂ = 0) →
      ∀ (τ : Fin ρ → Fin d) (Ψ₁ : fullRk k n d) (f : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)),
        (∀ Y : Matrix (Fin ρ ⊕ T) (Fin d) k, f.1 Y ≠ 0 → (Y.submatrix Sum.inl τ).det ≠ 0) → Bf Ψ₁ f = 0 := by
  intro hKP k _ _ _ _ n ρ d T _ _ ν ϖ hnd hρn hsm hun hν Bf hlact hquasi hkill τ Ψ₀ f hsupp
  classical
  obtain ⟨a, ha⟩ := GlobalTheory.T.rank_chart_bounded_coefficients k (Fin ρ) T (Fin d) τ f.1 f.2 hsupp
  obtain ⟨b₀, hb₀⟩ := GlobalTheory.T.rank_chart_shear_invariance k (Fin ρ) T (Fin d) f.1 f.2
  obtain ⟨b, hba, hbb⟩ : ∃ b : kˣ, box T (Fin ρ) b ≤ box T (Fin ρ) a ∧ box T (Fin ρ) b ≤ box T (Fin ρ) b₀ := by
    rcases le_total (valuation k (a : k)) (valuation k (b₀ : k)) with h | h
    · exact ⟨a, le_rfl, fun C hC r q => (hC r q).trans h⟩
    · exact ⟨b₀, fun C hC r q => (hC r q).trans h, le_rfl⟩

  have key : ∀ (Ψ : fullRk k n d) (X X' : SB (Matrix (Fin ρ ⊕ T) (Fin d) k)),
      (∀ Y : Matrix (Fin ρ ⊕ T) (Fin d) k, Y.rank ≤ ρ → X.1 Y = X'.1 Y) → Bf Ψ X = Bf Ψ X' := by
    intro Ψ X X' h
    have := hkill Ψ (X - X') (fun Y hY => by simp [h Y hY])
    rwa [map_sub, sub_eq_zero] at this

  have hext := fun θ : fullRk k ρ d => GlobalTheory.T.full_rank_box_indicator_representation k ρ d T b θ.1 θ.2
  let E : fullRk k ρ d → Matrix (Fin ρ ⊕ T) (Fin d) k → ℂ := fun θ => Classical.choose (hext θ)
  have hEmem : ∀ θ, E θ ∈ SB (Matrix (Fin ρ ⊕ T) (Fin d) k) := fun θ => (Classical.choose_spec (hext θ)).1
  have hEval : ∀ θ (Y : Matrix (Fin ρ ⊕ T) (Fin d) k), Y.rank ≤ ρ → E θ Y =
      Set.indicator {Z : Matrix (Fin ρ ⊕ T) (Fin d) k | ∃ C ∈ box T (Fin ρ) b, Z.toRows₂ = C * Z.toRows₁}
        (fun Z => θ.1 Z.toRows₁) Y := fun θ => (Classical.choose_spec (hext θ)).2
  let e : Matrix T (Fin ρ) k → fullRk k ρ d → SB (Matrix (Fin ρ ⊕ T) (Fin d) k) := fun C θ =>
    ⟨omB ν ν (shearGL (-C)) 1 (E θ), omB_mem_SB ν ν _ _ (hEmem θ)⟩
  have hev : ∀ C θ (Y : Matrix (Fin ρ ⊕ T) (Fin d) k), Y.rank ≤ ρ → (e C θ).1 Y =
      Set.indicator {Z : Matrix (Fin ρ ⊕ T) (Fin d) k | ∃ C ∈ box T (Fin ρ) b, Z.toRows₂ = C * Z.toRows₁}
        (fun Z => θ.1 Z.toRows₁) (shear (-C) Y) := by
    intro C θ Y hY
    show omB ν ν (shearGL (-C)) 1 (E θ) Y = _
    rw [omB_shearGL]
    exact hEval θ _ ((rank_shear_le _ _).trans hY)

  have hD : ∀ (C : Matrix T (Fin ρ) k) (Ψ : fullRk k n d) (θ : fullRk k ρ d), Bf Ψ (e C θ) = 0 := by
    intro C
    let Dq : fullRk k n d →ₗ[ℂ] fullRk k ρ d →ₗ⋆[ℂ] ℂ :=
      LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun Ψ θ => Bf Ψ (e C θ))
        (fun Ψ Ψ' θ => by simp [map_add])
        (fun c Ψ θ => by simp)
        (fun Ψ θ θ' => by
          rw [← map_add]
          refine key Ψ _ _ fun Y hY => ?_
          simp only [Submodule.coe_add, Pi.add_apply]
          rw [hev C _ Y hY, hev C _ Y hY, hev C _ Y hY]
          simp only [Set.indicator_apply, Submodule.coe_add, Pi.add_apply]
          split_ifs <;> simp)
        (fun c Ψ θ => by
          rw [← LinearMap.map_smulₛₗ]
          refine key Ψ _ _ fun Y hY => ?_
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [hev C _ Y hY, hev C _ Y hY]
          simp only [Set.indicator_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> simp)
    have H := GlobalTheory.T.invariant_bilinear_full_rank_vanishes hKP k n ρ d ν ϖ hnd hρn hsm hun hν Dq ?_ ?_
    · intro Ψ θ; exact H Ψ θ
    · intro g Ψ₁ Ψ₁' Ψ₂ h
      exact hlact g Ψ₁ Ψ₁' _ h
    · intro h
      obtain ⟨m, hm, hm'⟩ := hquasi h
      refine ⟨m, hm, fun Ψ₁ Ψ₁' θ θ' h1 h2 => ?_⟩
      let X' : SB (Matrix (Fin ρ ⊕ T) (Fin d) k) := ⟨fun Y => (e C θ).1 (Y * h.1), by
        have := comp_mul_mem_SB 1 h (e C θ).2
        simp only [Units.val_one, Matrix.one_mul] at this
        exact this⟩
      show (m : ℂ) * Bf Ψ₁' (e C θ') = Bf Ψ₁ (e C θ)
      rw [key Ψ₁' (e C θ') X' ?_]
      · exact hm' Ψ₁ Ψ₁' (e C θ) X' h1 rfl
      intro Y hY
      show (e C θ').1 Y = (e C θ).1 (Y * h.1)
      rw [hev C θ' Y hY, hev C θ (Y * h.1) ((rank_mul_le_left _ _).trans hY), shear_mul_right]
      have hc : ∀ C' : Matrix T (Fin ρ) k, ((shear (-C) Y).toRows₂ * h.1 = C' * ((shear (-C) Y).toRows₁ * h.1) ↔
          (shear (-C) Y).toRows₂ = C' * (shear (-C) Y).toRows₁) := fun C' => by
        rw [← Matrix.mul_assoc]
        refine ⟨fun e' => ?_, fun e' => by rw [e']⟩
        have := congrArg (· * (h⁻¹ : GL (Fin d) k).1) e'
        simpa [Matrix.mul_assoc] using this
      simp only [Set.indicator_apply, Set.mem_setOf_eq, toRows₁_mul_right, toRows₂_mul_right, hc, h2]

  haveI : Finite (box T (Fin ρ) a ⧸ (box T (Fin ρ) b).addSubgroupOf (box T (Fin ρ) a)) := finite_box a b
  letI : Fintype (box T (Fin ρ) a ⧸ (box T (Fin ρ) b).addSubgroupOf (box T (Fin ρ) a)) := Fintype.ofFinite _
  have hθmem : ∀ C : Matrix T (Fin ρ) k, (fun Y₁ : Matrix (Fin ρ) (Fin d) k => f.1 (stack Y₁ C)) ∈ fullRk k ρ d := by
    intro C
    refine ⟨GlobalTheory.LocFlat.ContrBil.comp_mem_SB f.2 (continuous_stack C) continuous_toRows₁_fun
      (fun Y₁ => toRows₁_stack Y₁ C), fun Y₁ hY₁ => ?_⟩
    by_contra hne
    apply hY₁
    have := hsupp _ hne
    rw [submatrix_inl_eq, toRows₁_stack] at this
    simpa using rank_eq_of_minor τ Y₁ this
  let θq : (box T (Fin ρ) a ⧸ (box T (Fin ρ) b).addSubgroupOf (box T (Fin ρ) a)) → fullRk k ρ d := fun q =>
    ⟨_, hθmem ((q.out : box T (Fin ρ) a) : Matrix T (Fin ρ) k)⟩
  let Φ : SB (Matrix (Fin ρ ⊕ T) (Fin d) k) := ∑ q, e ((q.out : box T (Fin ρ) a) : Matrix T (Fin ρ) k) (θq q)
  rw [key Ψ₀ f Φ ?_, map_sum]
  · exact Finset.sum_eq_zero fun q _ => hD _ _ _
  intro Y hY
  simp only [Φ, Submodule.coe_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun q _ => hev _ _ Y hY]
  by_cases hd : (Y.submatrix Sum.inl τ).det = 0
  · have hf0 : f.1 Y = 0 := by by_contra h; exact hsupp Y h hd
    rw [hf0]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    simp only [Set.indicator_apply]
    split_ifs
    · show f.1 (stack (shear _ Y).toRows₁ _) = 0
      by_contra h
      exact hsupp _ h (by rwa [submatrix_inl_eq, toRows₁_stack, toRows₁_shear, ← submatrix_inl_eq])
    · rfl
  · obtain ⟨C, hC⟩ := GlobalTheory.T.rank_chart_stack_decomposition k (Fin ρ) T (Fin d) τ Y (by simpa using hY) hd
    generalize hY₁ : Y.toRows₁ = Y₁ at hC
    subst hC
    have hd' : (Y₁.submatrix id τ).det ≠ 0 := by rwa [submatrix_inl_eq, toRows₁_stack] at hd
    have hterm : ∀ q : box T (Fin ρ) a ⧸ (box T (Fin ρ) b).addSubgroupOf (box T (Fin ρ) a),
        Set.indicator {Z : Matrix (Fin ρ ⊕ T) (Fin d) k | ∃ C ∈ box T (Fin ρ) b, Z.toRows₂ = C * Z.toRows₁}
          (fun Z => (θq q).1 Z.toRows₁) (shear (-((q.out : box T (Fin ρ) a) : Matrix T (Fin ρ) k)) (stack Y₁ C)) =
        if -C + ((q.out : box T (Fin ρ) a) : Matrix T (Fin ρ) k) ∈ box T (Fin ρ) b then f.1 (stack Y₁ C) else 0 := by
      intro q
      set Cq : Matrix T (Fin ρ) k := ((q.out : box T (Fin ρ) a) : Matrix T (Fin ρ) k)
      rw [shear_stack]
      have hiff : (∃ C' ∈ box T (Fin ρ) b, (stack Y₁ (C + -Cq)).toRows₂ = C' * (stack Y₁ (C + -Cq)).toRows₁) ↔
          -C + Cq ∈ box T (Fin ρ) b := by
        simp only [stack, toRows₁_fromRows, toRows₂_fromRows]
        constructor
        · rintro ⟨C', hC', he⟩
          rw [← eq_of_mul_eq_of_minor τ Y₁ hd' he] at hC'
          have := (box T (Fin ρ) b).neg_mem hC'
          rwa [neg_add, neg_neg] at this
        · intro h
          refine ⟨C + -Cq, ?_, rfl⟩
          have := (box T (Fin ρ) b).neg_mem h
          rwa [neg_add, neg_neg] at this
      simp only [Set.indicator_apply, Set.mem_setOf_eq, hiff]
      split_ifs with h
      · show f.1 (stack (stack Y₁ (C + -Cq)).toRows₁ Cq) = f.1 (stack Y₁ C)
        rw [toRows₁_stack]
        have := hb₀ (stack Y₁ C) (-C + Cq) (hbb h)
        rwa [shear_stack, add_neg_cancel_left] at this
      · rfl
    rw [Finset.sum_congr rfl fun q _ => hterm q, sum_ite_out _ _ hba]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h ((box T (Fin ρ) a).neg_mem (ha Y₁ C hne))
end GlobalTheory.RankChart
