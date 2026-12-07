-- Prove2me | solution 1 for GlobalTheory.ThK.InducedCoeff.exists_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:46.374793+00:00
-- url     : https://prove2.me/submissions/a9b2e77a-c37e-49b1-8f10-d78c43ceb7bd

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParDec
import Definitions.hex_dc.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneWittDecompositionStatement
import Definitions.hex_28.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRepStatement
import Definitions.hex_f2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatePointsSmoothFiniteSpanStatement
import Definitions.hex_6d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrbitMeasureStatement
import Definitions.hex_05.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneParabolicDecompositionStatement
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishesAltBis
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConjMaxCompact
import Definitions.hex_43.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalBasisExtension
import Theorems.hex_7e.hex_97.Thm_GlobalTheory_ThK_InducedCoeff_exists_common
import Theorems.hex_e8.hex_ea.Thm_GlobalTheory_ThK_InducedCoeff_exists_matrix_rep
import Theorems.hex_ff.hex_b8.Thm_GlobalTheory_ThK_InducedCoeff_star_mem_goodAlg
import Theorems.hex_03.hex_0c.Thm_GlobalTheory_ThK_InducedCoeff_separates
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_9d.hex_06.Thm_GlobalTheory_AdelicU_mem_infPts
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_43.hex_6b.Thm_GlobalTheory_CtTyp_coe_twAbs
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_87.hex_07.Thm_GlobalTheory_GLTwoHecke_dg_val
import Theorems.hex_ae.hex_8e.Thm_GlobalTheory_GLTwoHecke_up_val
import Theorems.hex_ad.hex_3c.Thm_GlobalTheory_GLTwoHecke_wy_val
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_0c.hex_72.Thm_GlobalTheory_IdTorus_archUnit_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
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
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_fd.hex_75.Thm_GlobalTheory_StdPar_RealConj_commute_real_fin
import Theorems.hex_f2.hex_73.Thm_GlobalTheory_T_cusp_form_constant_term_vanishes_alt
import Theorems.hex_37.hex_30.Thm_GlobalTheory_T_hyperbolic_plane_orbit_measure
import Theorems.hex_ea.hex_77.Thm_GlobalTheory_T_hyperbolic_plane_parabolic_decomposition
import Theorems.hex_70.hex_48.Thm_GlobalTheory_T_isParDec_mul_and_inv
import Theorems.hex_98.hex_57.Thm_GlobalTheory_T_stone_weierstrass_finite_rep
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_1e.hex_85.Thm_GlobalTheory_ThetaLatIndex_exists_common
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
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
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
attribute [local simp] GlobalTheory.GLTwoHecke.dg_val
attribute [local simp] GlobalTheory.GLTwoHecke.up_val
attribute [local simp] GlobalTheory.GLTwoHecke.wy_val
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.IdTorus.archUnit_zero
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
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InducedCoeff
set_option maxHeartbeats 800000
namespace GlobalTheory.ThK.InducedCoeff
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (hσ : ∀ x, σ (σ x) = x) (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁), (∀ i j, σ (W.J j i) = -W.J i j) → n = n₁ + 2 →
      form σ W.J H.x H.x = 0 → form σ W.J H.y H.y = 0 → form σ W.J H.x H.y = 1 →
      (∀ u, form σ W.J (H.ι *ᵥ u) H.x = 0 ∧ form σ W.J (H.ι *ᵥ u) H.y = 0) → H.ιᵀ * W.J * H.ι.map σ = W₁.J →
      ∀ (c₀ : E) (hc₀ : c₀ ≠ 0), IsHermND σ (c₀ • W₁.J.map σ) → IsHermND σ (c₀ • W.J.map σ) →
      ∀ M : UA σ W₁.J → UA σ W.J, Continuous M → (∀ h₁, IsLevi (W₁ := W₁) H 1 h₁ (M h₁)) →
      (∀ γ ∈ ratU σ W₁.J, M γ ∈ ratU σ W.J) →
      ∀ (r : ℕ) (Xf Yf : Matrix (Fin n₁) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ (c₀ • W₁.J.map σ) Xf Yf →
      ∀ X' Y' : Matrix (Fin n) (Fin (r + 1)) E, GlobalTheory.SiegelSet.IsWittFrame σ (c₀ • W.J.map σ) X' Y' →
      (∀ k, X' k 0 = H.x k) → (∀ k, Y' k 0 = c₀⁻¹ * H.y k) →
      (∀ (k : Fin n) (i : Fin r), X' k i.succ = (H.ι * Xf) k i ∧ Y' k i.succ = (H.ι * Yf) k i) → ∀ S' : Finset (Fin r),
      ∀ χ : Chr F E, (∀ t : Eˣ, χ (Units.map (inclR (F := F) (E := E) (AF F)).toMonoidHom t) = 1) → Continuous (fun t : (AE F E)ˣ => (χ t : ℂ)) →
      ∀ K₁ : Subgroup (GAd σ (c₀ • W₁.J.map σ)), GlobalTheory.UAut.IsMaxCpt σ (c₀ • W₁.J.map σ) K₁ →
      ∀ ψ : GAd σ (c₀ • W₁.J.map σ) → ℂ, GlobalTheory.StdPar.IsCuspOn σ (c₀ • W₁.J.map σ) Xf Yf S' K₁ ψ →
      ∀ K' : Subgroup (GAd σ (c₀ • W.J.map σ)), GlobalTheory.UAut.IsMaxCpt σ (c₀ • W.J.map σ) K' → (∀ y ∈ K₁, GlobalTheory.ThK.CuspTransfer.emb hσ W W₁ hc₀ M y ∈ K') →
      (∀ (t : (AE F E)ˣ) (y : GAd σ (c₀ • W₁.J.map σ)) (g : GAd σ (c₀ • W.J.map σ)), GlobalTheory.ThK.InducedCons.IsParDec hσ W W₁ H hc₀ X' M t y g → g ∈ K' → y ∈ K₁) →
      ∀ Kf : Subgroup (GAd σ (c₀ • W.J.map σ)), IsCompact (Kf : Set (GAd σ (c₀ • W.J.map σ))) → Kf ≤ finPts σ (c₀ • W.J.map σ) →
      ∀ U : Subgroup (GAd σ (c₀ • W.J.map σ)), IsOpen (U : Set (GAd σ (c₀ • W.J.map σ))) → U ⊓ finPts σ (c₀ • W.J.map σ) ≤ Kf →
      ∃ (d : ℕ) (ψs : Fin (d + 1) → GAd σ (c₀ • W₁.J.map σ) → ℂ) (a : Fin (d + 1) → GAd σ (c₀ • W.J.map σ) → ℂ),
      (∀ i, GlobalTheory.StdPar.IsCuspOn σ (c₀ • W₁.J.map σ) Xf Yf S' K₁ (ψs i)) ∧ ψs 0 = ψ ∧ (∀ i, a i 1 = if i = 0 then 1 else 0) ∧
      (∀ (t : (AE F E)ˣ) (y : GAd σ (c₀ • W₁.J.map σ)) (p : GAd σ (c₀ • W.J.map σ)), GlobalTheory.ThK.InducedCons.IsParDec hσ W W₁ H hc₀ X' M t y p → ∀ k ∈ K', ∀ k₂ ∈ Kf, ∀ k' ∈ K', ∀ k₂' ∈ Kf,
        p * (k * k₂) = k' * k₂' → ∀ z, ∑ i, ψs i z * a i (k' * k₂') = (χ t : ℂ) * ∑ i, ψs i (z * y) * a i (k * k₂)) ∧
      (∃ U' : Subgroup (GAd σ (c₀ • W.J.map σ)), IsOpen (U' : Set (GAd σ (c₀ • W.J.map σ))) ∧ ∀ u ∈ U', u ∈ finPts σ (c₀ • W.J.map σ) → ∀ k ∈ K', ∀ k₂ ∈ Kf, ∀ i,
        a i (k * k₂ * u) = a i (k * k₂)) ∧
      (∀ i, ContinuousOn (a i) {g : GAd σ (c₀ • W.J.map σ) | ∃ k ∈ K', ∃ k₂ ∈ Kf, g = k * k₂}) ∧
      (∀ i, ∀ k ∈ K', ∀ k₂ ∈ Kf, ∀ (e : ℕ) (γ : Fin e → ℝ → GAd σ (c₀ • W.J.map σ)), (∀ j, GlobalTheory.SiegelSet.IsRealLine σ (c₀ • W.J.map σ) (γ j)) → (∀ j s, γ j s ∈ K') →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : Fin e → ℝ => a i (k * k₂ * (List.ofFn fun j => γ j (t j)).prod)) ∧
      (∃ (e : ℕ) (b : Fin e → GAd σ (c₀ • W.J.map σ) → ℂ), (∀ j, ContinuousOn (b j) {g : GAd σ (c₀ • W.J.map σ) | ∃ k ∈ K', ∃ k₂ ∈ Kf, g = k * k₂}) ∧ (∀ i, ∃ c : Fin e → ℂ, ∀ g ∈ {g : GAd σ (c₀ • W.J.map σ) | ∃ k ∈ K', ∃ k₂ ∈ Kf, g = k * k₂}, a i g = ∑ j, c j * b j g) ∧
        ∀ j, ∀ k' ∈ K', ∃ c : Fin e → ℂ, ∀ g ∈ {g : GAd σ (c₀ • W.J.map σ) | ∃ k ∈ K', ∃ k₂ ∈ Kf, g = k * k₂}, b j (g * k') = ∑ l, c l * b l g) := by
  intro F E _ _ _ _ _ σ hCM hσ n n₁ W W₁ H hsk hn hxx hyy hxy hι hιJ c₀ hc₀ hH1 hH M hMc hML hMr r Xf Yf hWf X' Y' hW' hX0 hY0 hXs
    S' χ _ hχ K₁ hK₁ ψ hψ K' hK' _ hPK Kf hKf hKff U _ _
  obtain ⟨hmul, hinv⟩ := GlobalTheory.T.isParDec_mul_and_inv F E σ hCM hσ n n₁ W W₁ H hsk hn hxx hyy hxy hι hιJ c₀ hc₀ hH1 hH M hMc hML hMr r Xf Yf
    hWf X' Y' hW' hX0 hY0 hXs
  obtain ⟨hone, hPc, τ, η, hτ, hη, hu⟩ := GlobalTheory.T.hyperbolic_plane_orbit_measure F E σ hCM hσ n n₁ W W₁ H hsk hn hxx hyy hxy hι hιJ c₀ hc₀ hH1 hH M hMc
    hML hMr r Xf Yf hWf X' Y' hW' hX0 hY0 hXs
  have hre := GlobalTheory.T.hyperbolic_plane_parabolic_decomposition F E σ hCM hσ n n₁ W W₁ H hsk hn hxx hyy hxy hι hιJ c₀ hc₀ hH1 hH M hMc
    hML hMr r Xf Yf hWf X' Y' hW' hX0 hY0 hXs
  have hK'i : K' ≤ infPts σ _ := hK'.1.1
  have hcomm : ∀ k ∈ K', ∀ k₂ ∈ Kf, Commute k k₂ := fun k hk k₂ hk₂ =>
    GlobalTheory.StdPar.RealConj.commute_real_fin (hK'i hk) (hKff hk₂)
  let P : Subgroup (GAd σ (c₀ • W.J.map σ)) :=
    { carrier := {g | ∃ t y, GlobalTheory.ThK.InducedCons.IsParDec hσ W W₁ H hc₀ X' M t y g}
      one_mem' := ⟨1, 1, hone⟩
      mul_mem' := fun ⟨t, y, h⟩ ⟨t', y', h'⟩ => ⟨_, _, hmul _ _ _ _ _ _ h h'⟩
      inv_mem' := fun ⟨t, y, h⟩ => ⟨_, _, hinv _ _ _ h⟩ }
  let Kc : Subgroup (GAd σ (c₀ • W.J.map σ)) :=
    { carrier := {g | ∃ k ∈ K', ∃ k₂ ∈ Kf, g = k * k₂}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one _).symm⟩
      mul_mem' := by
        rintro _ _ ⟨k, hk, k₂, hk₂, rfl⟩ ⟨l, hl, l₂, hl₂, rfl⟩
        exact ⟨_, mul_mem hk hl, _, mul_mem hk₂ hl₂, (hcomm l hl k₂ hk₂).symm.mul_mul_mul_comm k l₂⟩
      inv_mem' := by
        rintro _ ⟨k, hk, k₂, hk₂, rfl⟩
        exact ⟨_, inv_mem hk, _, inv_mem hk₂, by rw [(hcomm k hk k₂ hk₂).eq, mul_inv_rev]⟩ }
  have hKc : IsCompact (Kc : Set (GAd σ (c₀ • W.J.map σ))) := by
    convert (hK'.1.2.prod hKf).image continuous_mul using 1
    ext g
    exact ⟨fun ⟨k, hk, k₂, hk₂, e⟩ => ⟨(k, k₂), ⟨hk, hk₂⟩, e.symm⟩, fun ⟨p, hp, e⟩ => ⟨p.1, hp.1, p.2, hp.2, e.symm⟩⟩
  have hQ : IsCompact ((P ⊓ Kc : Subgroup _) : Set (GAd σ (c₀ • W.J.map σ))) := hKc.inter_left hPc
  haveI := isCompact_iff_compactSpace.1 hQ
  have hdec : ∀ q : (P ⊓ Kc : Subgroup _), GlobalTheory.ThK.InducedCons.IsParDec hσ W W₁ H hc₀ X' M (τ q) (η q) q := fun q => by
    obtain ⟨t, y, h⟩ := q.2.1
    rw [(hu _ _ _ h).1, (hu _ _ _ h).2]
    exact h
  let ηh : (P ⊓ Kc : Subgroup _) →* GAd σ (c₀ • W₁.J.map σ) :=
    MonoidHom.mk' (fun q => η q) fun a b => (hu _ _ _ (hmul _ _ _ _ _ _ (hdec a) (hdec b))).2
  let τh : (P ⊓ Kc : Subgroup _) →* (AE F E)ˣ :=
    MonoidHom.mk' (fun q => τ q) fun a b => (hu _ _ _ (hmul _ _ _ _ _ _ (hdec a) (hdec b))).1
  have hηc : Continuous ηh := hη.comp_continuous continuous_subtype_val fun q => q.2.1
  have hτc : Continuous τh := hτ.comp_continuous continuous_subtype_val fun q => q.2.1
  obtain ⟨hcusp, hfd⟩ := GlobalTheory.T.cusp_form_constant_term_vanishes_alt F E σ hCM n₁ _ hH1 r Xf Yf hWf S' K₁ hK₁.1.1 ψ hψ ηh.range (isCompact_range hηc) (by
    rintro _ ⟨q, rfl⟩
    obtain ⟨t₁, h⟩ := hre _ _ _ (hdec q)
    refine hPK _ _ _ h ?_
    obtain ⟨k, hk, k₂, hk₂, e⟩ := q.2.2
    have : ofInf σ _ (projInf σ _ (q : GAd σ (c₀ • W.J.map σ))) = k := ext_inf_fin σ _
      (by simp [e, mem_finPts.1 (hKff hk₂)]) (by simp [mem_infPts.1 (hK'i hk)])
    rw [this]
    exact hk)
  obtain ⟨d, v, hvS, hvs, hvi⟩ : ∃ (d : ℕ) (v : Fin d → GAd σ (c₀ • W₁.J.map σ) → ℂ),
      (∀ i, v i ∈ {f : GAd σ (c₀ • W₁.J.map σ) → ℂ | ∃ y ∈ ηh.range, f = fun g => ψ (g * y)}) ∧
      Submodule.span ℂ (Set.range v) = Submodule.span ℂ {f : GAd σ (c₀ • W₁.J.map σ) → ℂ | ∃ y ∈ ηh.range, f = fun g => ψ (g * y)} ∧
      LinearIndependent ℂ v := ⟨_, Submodule.exists_fun_fin_finrank_span_eq ℂ _⟩
  have hvc : ∀ i, GlobalTheory.StdPar.IsCuspOn σ (c₀ • W₁.J.map σ) Xf Yf S' K₁ (v i) := fun i => by
    obtain ⟨y, hy, e⟩ := hvS i
    exact e ▸ hcusp y hy
  obtain ⟨ρ, hρ, law⟩ := exists_matrix_rep ηh hηc ((Circle.coeHom.comp χ).comp τh) (hχ.comp hτc) hvi
    (fun i => (hvc i).1.cont) fun q i => by
      obtain ⟨y, hy, e⟩ := hvS i
      rw [hvs, e]
      exact Submodule.subset_span ⟨ηh q * y, mul_mem ⟨q, rfl⟩ hy, funext fun z => congrArg ψ (mul_assoc _ _ _)⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin d → ℂ, ∑ i, c i • v i = ψ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (hvs ▸ Submodule.subset_span ⟨1, one_mem _, funext fun z => by rw [mul_one]⟩)
  obtain ⟨f, hfA, hf1, hfq⟩ := GlobalTheory.T.stone_weierstrass_finite_rep _ (P ⊓ Kc) hQ d ρ hρ (biFin (goodAlg σ (c₀ • W.J.map σ)) Kc)
    (fun f ⟨V, hV, hf⟩ => (hV.2 f hf).1.1) (fun f ⟨V, hV, hf⟩ => ⟨_, hV.star star_mem_goodAlg, f, hf, rfl⟩)
    (fun x hx y hy hxy => separates hCM hH hKc hx.2 hy.2 hxy)
    (fun f ⟨V, hV, hf⟩ => ⟨V, hV.1, hf, fun w hw => ⟨V, hV, hw⟩, fun w hw q hq => ((hV.2 w hw).2 q hq.2).1⟩) c
  let a : Fin (d + 1) → GAd σ (c₀ • W.J.map σ) → ℂ := Fin.cons 1 fun i => f i - algebraMap ℂ _ (c i)
  have haA : ∀ i, a i ∈ biFin (goodAlg σ (c₀ • W.J.map σ)) Kc := fun i =>
    Fin.cases (one_mem _) (fun i => sub_mem (hfA i) (Subalgebra.algebraMap_mem _ _)) i
  have hsum : ∀ z g, ∑ i, (Fin.cons ψ v : Fin (d + 1) → _ → ℂ) i z * a i g = ∑ i, v i z * f i g := fun z g => by
    rw [Fin.sum_univ_succ, ← hc]
    simp [a, mul_sub, mul_comm]
  obtain ⟨V, hV, haV⟩ := exists_common haA
  haveI := hV.1
  choose Ua hUa hUa' using fun i => (hV.2 _ (haV i)).1.2.2
  let b := Module.finBasis ℂ V
  have hb : ∀ w ∈ V, ∃ c : Fin (Module.finrank ℂ V) → ℂ, ∀ g, w g = ∑ j, c j * (b j).1 g := fun w hw =>
    ⟨b.repr ⟨w, hw⟩, fun g => by
      have := (congrFun (congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)) g).symm
      simpa only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using this⟩
  refine ⟨d, Fin.cons ψ v, a, fun i => Fin.cases hψ hvc i, rfl, fun i => Fin.cases (by simp [a]) (fun i => by simp [a, hf1]) i,
    fun t y p hp k hk k₂ hk₂ k' hk' k₂' hk₂' e z => ?_,
    ⟨⨅ i, Ua i, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hUa,
      fun u hu huf k _ k₂ _ i => hUa' i u (Subgroup.mem_iInf.1 hu i) huf _⟩,
    fun i => (hV.2 _ (haV i)).1.1.continuousOn, fun i k _ k₂ _ e γ hγ _ => (hV.2 _ (haV i)).1.2.1 e γ hγ _,
    _, fun j => (b j).1, fun j => (hV.2 _ (b j).2).1.1.continuousOn, fun i => (hb _ (haV i)).imp fun _ h g _ => h g,
    fun j k' hk' => (hb _ ((hV.2 _ (b j).2).2 k' ⟨k', hk', 1, one_mem _, (mul_one _).symm⟩).2).imp fun _ h g _ => h g⟩
  have hpK : p ∈ Kc := by
    rw [eq_mul_inv_of_mul_eq e]
    exact mul_mem ⟨_, hk', _, hk₂', rfl⟩ (inv_mem (show k * k₂ ∈ Kc from ⟨_, hk, _, hk₂, rfl⟩))
  have h1 := law ⟨p, ⟨t, y, hp⟩, hpK⟩ (fun i => f i (k * k₂)) z
  rw [← hfq] at h1
  rw [hsum, hsum, ← e, ← (hu _ _ _ hp).1, ← (hu _ _ _ hp).2]
  exact h1
end GlobalTheory.ThK.InducedCoeff
