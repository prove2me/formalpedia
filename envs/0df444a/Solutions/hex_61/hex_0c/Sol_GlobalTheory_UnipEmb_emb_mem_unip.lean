-- Prove2me | solution 1 for GlobalTheory.UnipEmb.emb_mem_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:33:00.903617+00:00
-- url     : https://prove2.me/submissions/b8bcbe5c-c0bb-4dd8-bf0e-4329e4151689

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocAdMul
import Definitions.hex_d2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnipotentEmbeddingActionStatement
import Definitions.hex_03.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanColumnInclusionStatement
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitProjectionColumnSpanMemStatement
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitProjectionOrthogonalColumnFixedStatement
import Definitions.hex_ff.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryFixesOrthogonalComplementStatement
import Definitions.hex_de.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalConjugateDisplacementSpanStatement
import Definitions.hex_10.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleBlockPlacementIndexValueStatement
import Definitions.hex_44.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisLocalBlockForm
import Theorems.hex_44.hex_43.Thm_GlobalTheory_UnipEmb_matHom_emb_mulVec
import Theorems.hex_12.hex_6c.Thm_GlobalTheory_UnipEmb_locInc_splitIncl_mem
import Theorems.hex_2f.hex_e4.Thm_GlobalTheory_UnipEmb_splitProj_compFin_mem_span
import Theorems.hex_7e.hex_82.Thm_GlobalTheory_UnipEmb_colPerp_pair_eq_zero
import Theorems.hex_e3.hex_39.Thm_GlobalTheory_UnipEmb_splitHom_comp_mulVec_eq
import Theorems.hex_6a.hex_9a.Thm_GlobalTheory_UnipEmb_conj_unip_sub_one_mulVec_mem
import Theorems.hex_a3.hex_b4.Thm_GlobalTheory_UnipEmb_tripPlace_symm_fst
import Theorems.hex_82.hex_ad.Thm_GlobalTheory_UnipEmb_tri_lt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_f2.hex_6f.Thm_GlobalTheory_CuspBlock_tripPlace_symm_fst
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
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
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
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.UnipEmb
namespace GlobalTheory.UnipEmb
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (Xf Yf : Matrix (Fin n) (Fin r) E), IsWittFrame σ J Xf Yf → ∀ (v : HeightOneSpectrum (𝓞 F)) (t : E →ₐ[F] Fv F v) (C : GL (Fin n) E), GlobalTheory.BlockForms.IsAdapted σ J Xf Yf C →
    ∀ (S : Finset (Fin r)) (l d : ℕ), (∀ j : Fin r, l ≤ j.val → j.val + 1 < l + d → j ∉ S) → (∃ k ∈ S, k.val + 1 = l + d) →
      (l = 0 ∨ ∃ p ∈ S, p.val + 1 = l) → ∀ (hld : l + d ≤ n),
      ∀ g ∈ GlobalTheory.SmGL.unipRad (Fv F v) (tripPlace hld), ∀ x : GLoc σ J v,
        IsCompAt σ J t (Matrix.GeneralLinearGroup.map (t : E →+* Fv F v) C) g x → emb σ J v x ∈ GlobalTheory.StdPar.unip σ J Xf S := by
  intro F E _ _ _ _ _ _ σ hCM n J hJ r Xf Yf hWF v t C hC S l d hgap hk hp hld g hg x hx
  classical
  have hbl' : ∀ k : Fin n, ((tripPlace hld).symm k).1 = if k.val < l then 0 else if k.val < l + d then 1 else 2 :=
    fun k => tripPlace_symm_fst hld k
  obtain ⟨k0, hk0S, hk0⟩ := hk
  have hldr : l + d ≤ r := by have := k0.2; omega
  have hrn : r ≤ n := by have := hC.le; omega
  set B : GL (Fin n) (Fv F v) := Matrix.GeneralLinearGroup.map (t : E →+* Fv F v) C with hB
  set tx : Fin r → Fin n → Fv F v := fun i a => t (Xf a i) with htx
  set sx : Fin r → Fin n → Fv F v := fun i a => (t.comp σ) (Xf a i) with hsx

  have hcol : ∀ (k : Fin n) (hk : k.val < r), (fun a => B.1 a k) = tx ⟨k.val, hk⟩ := by
    intro k hk; funext a
    show t (C.1 a k) = _
    rw [hC.colX k ⟨k.val, hk⟩ rfl a]

  let Ann : Submodule (Fv F v) (Fin n → Fv F v) :=
    { carrier := {u | ∀ i : Fin r, i.val < l + d → u ⬝ᵥ (J.map t *ᵥ tx i) = 0}
      add_mem' := fun {a b} ha hb i hi => by rw [add_dotProduct, ha i hi, hb i hi, add_zero]
      zero_mem' := fun i _ => zero_dotProduct _
      smul_mem' := fun c a ha i hi => by rw [smul_dotProduct, ha i hi, smul_zero] }
  have mem_Ann : ∀ u, u ∈ Ann ↔ ∀ i : Fin r, i.val < l + d → u ⬝ᵥ (J.map t *ᵥ tx i) = 0 := fun u => Iff.rfl
  have sx_Ann : ∀ j, sx j ∈ Ann := by
    intro j
    rw [mem_Ann]
    intro i _
    have e := congrFun (congrFun hWF.xx j) i
    have e2 : sx j ⬝ᵥ (J.map t *ᵥ tx i) = t ((Formalism.UG.cT (σ : E →+* E) Xf * J * Xf) j i) := by
      simp only [hsx, htx, dotProduct, mulVec, Matrix.mul_apply, Formalism.UG.cT, Matrix.map_apply, Matrix.transpose_apply,
        map_sum, map_mul, AlgHom.comp_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      rfl
    rw [e2, e]; simp
  have span_Ann : ∀ I : Set (Fin r), Submodule.span (Fv F v) (sx '' I) ≤ Ann :=
    fun I => Submodule.span_le.2 (by rintro _ ⟨j, -, rfl⟩; exact sx_Ann j)

  have F1 : ∀ (g' : GL (Fin n) (Fv F v)), g' ∈ GlobalTheory.SmGL.unipRad (Fv F v) (tripPlace hld) → ∀ z,
      ((B * g' * B⁻¹).1 - 1) *ᵥ z ∈ Submodule.span (Fv F v) (tx '' {i | i.val < l + d}) := by
    intro g' hg' z
    refine Submodule.span_mono ?_ (conj_unip_sub_one_mulVec_mem _ g' hg' B z)
    rintro _ ⟨k, ⟨j, hkj, -⟩, rfl⟩
    rw [hbl' k, hbl' j] at hkj
    have hk2 := (tri_lt hkj).2.1
    exact ⟨⟨k.val, by omega⟩, hk2, (hcol k (by omega)).symm⟩
  have F2 : ∀ (g' : GL (Fin n) (Fv F v)), g' ∈ GlobalTheory.SmGL.unipRad (Fv F v) (tripPlace hld) → ∀ j : Fin r,
      ((B * g' * B⁻¹).1 - 1) *ᵥ tx j ∈ Submodule.span (Fv F v)
        (tx '' {i | i.val < j.val ∧ i.val < l + d ∧ l ≤ j.val ∧ (j.val < l + d → i.val < l)}) := by
    intro g' hg' j
    have hj : tx j = B.1 *ᵥ Pi.single (⟨j.val, by omega⟩ : Fin n) 1 := by
      rw [Matrix.mulVec_single_one, ← hcol ⟨j.val, by omega⟩ j.2]; rfl
    have hBi : (B⁻¹).1 *ᵥ tx j = Pi.single (⟨j.val, by omega⟩ : Fin n) 1 := by
      rw [hj, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    refine Submodule.span_mono ?_ (conj_unip_sub_one_mulVec_mem _ g' hg' B (tx j))
    rintro _ ⟨k, ⟨j', hkj, hne⟩, rfl⟩
    rw [hBi] at hne
    have hj' : j' = ⟨j.val, by omega⟩ := by
      by_contra hc; exact hne (Pi.single_eq_of_ne hc 1)
    rw [hj', hbl' k, hbl' _] at hkj
    have := tri_lt hkj
    simp only [Fin.val_mk] at this
    exact ⟨⟨k.val, by omega⟩, this, (hcol k (by omega)).symm⟩

  have G3 : ∀ (x' : GLoc σ J v) (g' : GL (Fin n) (Fv F v)), g' ∈ GlobalTheory.SmGL.unipRad (Fv F v) (tripPlace hld) →
      (splitHom σ J t x').1 = (B * g' * B⁻¹).1 → ∀ u ∈ Ann, (splitHom σ J (t.comp σ) x').1 *ᵥ u = u := by
    intro x' g' hg' he u hu
    refine splitHom_comp_mulVec_eq hJ t x' _ (fun z => by rw [he]; exact F1 g' hg' z) u ?_
    intro w hw
    let P : Submodule (Fv F v) (Fin n → Fv F v) :=
      { carrier := {w | u ⬝ᵥ (J.map t *ᵥ w) = 0}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq] at *; rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c a ha => by
          simp only [Set.mem_setOf_eq] at *; rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero] }
    have : Submodule.span (Fv F v) (tx '' {i | i.val < l + d}) ≤ P :=
      Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact hu i hi)
    exact this hw

  have key : ∀ (x' : GLoc σ J v) (y : Fin n → AF F ⊗[F] E) (I' : Set (Fin r)),
      ((splitHom σ J t x').1 - 1) *ᵥ (fun k => splitProj t (compFin F E v (y k))) ∈ Submodule.span (Fv F v) (tx '' I') →
      ((splitHom σ J (t.comp σ) x').1 - 1) *ᵥ (fun k => splitProj (t.comp σ) (compFin F E v (y k))) = 0 →
      (matHom (AF F) σ J (emb σ J v x')).1 *ᵥ y - y ∈ GlobalTheory.StdPar.colSpan F Xf I' := by
    intro x' y I' h1 h2
    rw [matHom_emb_mulVec, add_sub_cancel_left]
    set w := ((matHom (Fv F v) σ J x').1 - 1) *ᵥ fun i => compFin F E v (y i) with hw0
    have hw : splitIncl hCM t (splitVec t w) + splitIncl hCM (t.comp σ) (splitVec (t.comp σ) w) = w :=
      (splitVecEquiv hCM t).symm_apply_apply w
    have e1 : ∀ τ : E →ₐ[F] Fv F v, splitVec τ w =
        ((splitHom σ J τ x').1 - 1) *ᵥ fun k => splitProj τ (compFin F E v (y k)) := by
      intro τ
      have hm : ((matHom (Fv F v) σ J x').1 - 1).map (splitProj τ) = (splitHom σ J τ x').1 - 1 := by
        ext i j
        rw [splitHom_val]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      rw [hw0, splitVec_mulVec, hm]
      rfl
    rw [e1, e1, h2] at hw
    have h0 : splitIncl hCM (t.comp σ) (0 : Fin n → Fv F v) = 0 := by funext i; simp [splitIncl]
    rw [h0, add_zero] at hw
    rw [← hw]
    exact locInc_splitIncl_mem hCM t Xf I' _ h1

  have Stab : ∀ (x' : GLoc σ J v) (g' : GL (Fin n) (Fv F v)), g' ∈ GlobalTheory.SmGL.unipRad (Fv F v) (tripPlace hld) →
      (splitHom σ J t x').1 = (B * g' * B⁻¹).1 → ∀ (I : Set (Fin r)), (∀ i ∈ I, ∀ i' : Fin r, i'.val < i.val → i' ∈ I) →
      ∀ y, y ∈ GlobalTheory.StdPar.colSpan F Xf I → (matHom (AF F) σ J (emb σ J v x')).1 *ᵥ y - y ∈ GlobalTheory.StdPar.colSpan F Xf I := by
    intro x' g' hg' he I hI y hy
    refine key x' y I ?_ ?_
    · have hq := splitProj_compFin_mem_span t Xf I y hy
      have hle : Submodule.span (Fv F v) (tx '' I) ≤
          (Submodule.span (Fv F v) (tx '' I)).comap (Matrix.mulVecLin ((splitHom σ J t x').1 - 1)) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, hi, rfl⟩
        refine Submodule.mem_comap.2 ?_
        rw [Matrix.mulVecLin_apply, he]
        refine Submodule.span_mono ?_ (F2 g' hg' i)
        rintro _ ⟨i', hi', rfl⟩
        exact ⟨i', hI i hi i' hi'.1, rfl⟩
      exact hle hq
    · have hu : (fun k => splitProj (t.comp σ) (compFin F E v (y k))) ∈ Ann :=
        span_Ann I (splitProj_compFin_mem_span (t.comp σ) Xf I y hy)
      rw [Matrix.sub_mulVec, G3 x' g' hg' he _ hu, Matrix.one_mulVec, sub_self]

  have hx1 : (splitHom σ J t x).1 = (B * g * B⁻¹).1 := hx
  have hxi : (splitHom σ J t x⁻¹).1 = (B * g⁻¹ * B⁻¹).1 := by
    have e : splitHom σ J t x = B * g * B⁻¹ := Units.ext hx
    rw [map_inv, e]; congr 1; group
  have hgi : g⁻¹ ∈ GlobalTheory.SmGL.unipRad (Fv F v) (tripPlace hld) := inv_mem hg
  have back : ∀ y, (matHom (AF F) σ J (emb σ J v x⁻¹)).1 *ᵥ ((matHom (AF F) σ J (emb σ J v x)).1 *ᵥ y) = y := by
    intro y; rw [Matrix.mulVec_mulVec, map_inv, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  have trivA : ∀ I : Set (Fin r), (∀ i ∈ I, ∀ i' : Fin r, i'.val < i.val → i' ∈ I) → ∀ y,
      y ∈ GlobalTheory.StdPar.colSpan F Xf I ↔ (matHom (AF F) σ J (emb σ J v x)).1 *ᵥ y ∈ GlobalTheory.StdPar.colSpan F Xf I := by
    intro I hI y
    constructor
    · intro hy
      have := add_mem hy (Stab x g hg hx1 I hI y hy)
      rwa [add_sub_cancel] at this
    · intro hy
      have := add_mem hy (Stab x⁻¹ g⁻¹ hgi hxi I hI _ hy)
      rwa [add_sub_cancel, back] at this
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun j => ?_, ?_⟩
  · refine ⟨fun y => trivA _ ?_ y, fun y hy => ?_⟩
    · rintro i ⟨k, hkS, hik, hkj⟩ i' hi'
      exact ⟨k, hkS, Fin.le_iff_val_le_val.2 (by have := Fin.le_iff_val_le_val.1 hik; omega), hkj⟩
    · refine key x y _ ?_ ?_
      · have hq := splitProj_compFin_mem_span t Xf {j} y hy
        have hle : Submodule.span (Fv F v) (tx '' {j}) ≤
            (Submodule.span (Fv F v) (tx '' {i | ∃ k ∈ S, i ≤ k ∧ k < j})).comap
              (Matrix.mulVecLin ((splitHom σ J t x).1 - 1)) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨i, hi, rfl⟩
          rw [Set.mem_singleton_iff] at hi
          subst hi
          refine Submodule.mem_comap.2 ?_
          rw [Matrix.mulVecLin_apply, hx1]
          refine Submodule.span_mono ?_ (F2 g hg i)
          rintro _ ⟨i', ⟨h1, h2, h3, h4⟩, rfl⟩
          refine ⟨i', ?_, rfl⟩
          by_cases hj : i.val < l + d
          · have h5 := h4 hj
            rcases hp with hp | ⟨p, hpS, hp⟩
            · omega
            · exact ⟨p, hpS, Fin.le_iff_val_le_val.2 (by omega), Fin.lt_iff_val_lt_val.2 (by omega)⟩
          · exact ⟨k0, hk0S, Fin.le_iff_val_le_val.2 (by omega), Fin.lt_iff_val_lt_val.2 (by omega)⟩
        exact hle hq
      · have hu : (fun k => splitProj (t.comp σ) (compFin F E v (y k))) ∈ Ann :=
          span_Ann {j} (splitProj_compFin_mem_span (t.comp σ) Xf {j} y hy)
        rw [Matrix.sub_mulVec, G3 x g hg hx1 _ hu, Matrix.one_mulVec, sub_self]
  · refine ⟨fun y => trivA _ ?_ y, fun y hy => ?_⟩
    · rintro i ⟨k, hkS, hik⟩ i' hi'
      exact ⟨k, hkS, Fin.le_iff_val_le_val.2 (by have := Fin.le_iff_val_le_val.1 hik; omega)⟩
    · refine key x y _ ?_ ?_
      · rw [hx1]
        refine Submodule.span_mono ?_ (F1 g hg _)
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i, ⟨k0, hk0S, Fin.le_iff_val_le_val.2 (by simp only [Set.mem_setOf_eq] at hi; omega)⟩, rfl⟩
      · have hu : (fun k => splitProj (t.comp σ) (compFin F E v (y k))) ∈ Ann := by
          rw [mem_Ann]
          intro i hi
          exact colPerp_pair_eq_zero hCM hJ t Xf _ y hy i ⟨k0, hk0S, Fin.le_iff_val_le_val.2 (by omega)⟩
        rw [Matrix.sub_mulVec, G3 x g hg hx1 _ hu, Matrix.one_mulVec, sub_self]
end GlobalTheory.UnipEmb
