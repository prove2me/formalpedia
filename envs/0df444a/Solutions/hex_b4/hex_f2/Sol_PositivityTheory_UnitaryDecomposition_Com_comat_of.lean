-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.Com.comat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:37.480533+00:00
-- url     : https://prove2.me/submissions/84347c96-f927-42a7-8b2f-48a00c7acb2e

import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Theorems.hex_8c.hex_89.Thm_PositivityTheory_UnitaryDecomposition_Com_cap_of
import Theorems.hex_75.hex_d9.Thm_PositivityTheory_UnitaryDecomposition_Com_one_le_diff
import Theorems.hex_da.hex_71.Thm_PositivityTheory_UnitaryDecomposition_Com_spread
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_61.hex_75.Thm_CompanionTheory_D_DSIC_hSmMod
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_07.hex_ad.Thm_CompanionTheory_D_Upq_Sm_IsSm_differentiableAt
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_26.hex_f6.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_EE_apply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_c0.hex_23.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_EE_apply
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_0f.hex_b5.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_two
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_40.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_bd
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_68.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx4_corner
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_d0.hex_2a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_bd
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_d6.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x2_coe_phi
import Theorems.hex_05.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding
import Theorems.hex_a1.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding_mul
import Theorems.hex_0c.hex_25.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_map
import Theorems.hex_a7.hex_ba.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_mul_levi_embedding
import Theorems.hex_f4.hex_7a.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding
import Theorems.hex_cf.hex_3f.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding_mul
import Theorems.hex_57.hex_92.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_map
import Theorems.hex_69.hex_5c.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_mul_levi_embedding
import Theorems.hex_ce.hex_ff.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding
import Theorems.hex_16.hex_fb.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding_mul
import Theorems.hex_35.hex_ab.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_map
import Theorems.hex_88.hex_3e.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_mul_levi_embedding
import Theorems.hex_32.hex_cb.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding
import Theorems.hex_25.hex_9d.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding_mul
import Theorems.hex_14.hex_77.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_map
import Theorems.hex_1f.hex_f2.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_mul_levi_embedding
import Theorems.hex_fa.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding
import Theorems.hex_e8.hex_47.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding_mul
import Theorems.hex_b9.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_map
import Theorems.hex_c1.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_mul_levi_embedding
import Theorems.hex_59.hex_24.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding
import Theorems.hex_b4.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding_mul
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_map
import Theorems.hex_26.hex_71.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_mul_levi_embedding
import Theorems.hex_7a.hex_5d.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding
import Theorems.hex_35.hex_15.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding_mul
import Theorems.hex_75.hex_e4.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_map
import Theorems.hex_f7.hex_12.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_mul_levi_embedding
import Theorems.hex_ef.hex_48.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding
import Theorems.hex_f4.hex_80.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding_mul
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_map
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_mul_levi_embedding
import Theorems.hex_23.hex_ad.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding
import Theorems.hex_f4.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding_mul
import Theorems.hex_0f.hex_d6.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_map
import Theorems.hex_93.hex_2c.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_mul_levi_embedding
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_43.hex_46.Thm_PositivityTheory_UnitaryDecomposition_Com_blk_single
import Theorems.hex_b9.hex_f7.Thm_PositivityTheory_UnitaryDecomposition_Com_corner
import Theorems.hex_0f.hex_e4.Thm_PositivityTheory_UnitaryDecomposition_Com_dsigC_map
import Theorems.hex_4e.hex_0c.Thm_PositivityTheory_UnitaryDecomposition_Com_qdet_int
import Theorems.hex_88.hex_b4.Thm_PositivityTheory_UnitaryDecomposition_Com_qminor_bd
import Theorems.hex_1e.hex_c8.Thm_PositivityTheory_UnitaryDecomposition_Com_root_of_ne
import Theorems.hex_65.hex_a4.Thm_PositivityTheory_UnitaryDecomposition_Com_smooth_map
import Theorems.hex_fb.hex_5b.Thm_PositivityTheory_UnitaryDecomposition_Com_th_proj
import Theorems.hex_7e.hex_f0.Thm_PositivityTheory_UnitaryDecomposition_Com_th_single
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x2.coe_phi
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] NFOne.sg_val
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos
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


section
noncomputable section
open Matrix Finset
namespace PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.DSIC Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
private theorem exists_norm_le_one_p_eq_smul_Th {n : ℕ} {ε : Fin (n + 1) → Bool} {lam : Fin (n + 1) → ℝ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → H →L[ℂ] H}
    (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hπ : Formalism.MainNotions.S.IsDS ε lam π) {S : Submodule ℂ H}
    {E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ S} (hS : IsSmMod ε π S E) (X : Dec ε lam π)
    {s : Fin (n + 1)} (hs : s ∈ X.S) :
    ∃ (i : Fin (n + 1)) (c0 : ℂ), ‖c0‖ ≤ 1 ∧ ∀ (x : Fin (n + 1) → S) (c : Fin (n + 1)),
      X.p s (fun l => (x l : H)) c =
        c0 • ((Th E (-((lam i : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2)) x c : S) : H) := by
  classical
  set mm : Fin (n + 1) → ℂ := fun j => (lam j : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2 with hmm
  have hq : ∀ (u : ℂ) (v : S), qdet E u v = (∏ j, (u + mm j)) • v := fun u v => cap_of hl hπ hS u v
  have hgl : GlRel E := hS.gl
  have hxs : ∀ x : Fin (n + 1) → S, (fun l => (x l : H)) ∈ SmT ε π := fun x l => (hS.mem _).1 (x l).2
  let Y : (Fin (n + 1) → S) → Fin (n + 1) → Fin (n + 1) → S := fun x t c =>
    if ht : t ∈ X.S then ⟨X.p t (fun l => (x l : H)) c, (hS.mem _).2 (X.p_sm t ht _ (hxs x) c)⟩ else 0
  have hYs : ∀ x t, t ∈ X.S → ∀ c, ((Y x t c : S) : H) = X.p t (fun l => (x l : H)) c := by
    intro x t ht c
    simp [Y, ht]
  have hEig : ∀ x t, t ∈ X.S → EE E (Y x t) = X.κ t • Y x t := by
    intro x t ht
    funext c
    apply Subtype.ext
    rw [EE_apply]
    simp only [Submodule.coe_sum, hS.act, Pi.smul_apply, Submodule.coe_smul, hYs x t ht]
    have h2 := congrFun (X.cas t ht _ (hxs x)) c
    simpa [casT] using h2
  have hSum : ∀ x, ∑ t ∈ X.S, Y x t = x := by
    intro x
    funext c
    apply Subtype.ext
    rw [Finset.sum_apply, Submodule.coe_sum, Finset.sum_congr rfl fun t ht => hYs x t ht c,
      ← Finset.sum_apply, X.sum _ (hxs x)]
  by_cases h0 : ∀ x : Fin (n + 1) → S, Y x s = 0
  · refine ⟨0, 0, by simp, fun x c => ?_⟩
    rw [← hYs x s hs c, h0 x]
    simp
  · push_neg at h0
    obtain ⟨x0, hx0⟩ := h0
    obtain ⟨i, hi⟩ := root_of_ne hgl hq (hEig x0 s hs) hx0
    set D := ∏ j ∈ univ.erase i, (-mm i + mm j) with hD
    have hD1 : 1 ≤ ‖D‖ := by
      rw [hD, norm_prod]
      calc (1 : ℝ) = ∏ j ∈ univ.erase i, (1 : ℝ) := by simp
        _ ≤ ∏ j ∈ univ.erase i, ‖-mm i + mm j‖ := by
          apply Finset.prod_le_prod (fun _ _ => zero_le_one)
          intro j hj
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have he : -mm i + mm j = ((lam j - lam i : ℝ) : ℂ) := by
            simp only [hmm]
            push_cast
            ring
          rw [he, Complex.norm_real, Real.norm_eq_abs]
          exact one_le_diff hl hji
    have hDne : D ≠ 0 := by
      intro h
      rw [h, norm_zero] at hD1
      linarith
    refine ⟨i, D⁻¹, ?_, fun x c => ?_⟩
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ hD1
    · have hT := th_proj hgl hq X.S (Y x) X.κ X.κ_inj (fun t ht => hEig x t ht) hs i hi
      rw [hSum x] at hT
      rw [hT, Pi.smul_apply, Submodule.coe_smul, smul_smul, inv_mul_cancel₀ hDne, one_smul, hYs x s hs c]
private theorem list_prod_E_apply_eq_dsigCW {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Matrix (Fin m) (Fin m) ℂ → H →L[ℂ] H} {S : Submodule ℂ H} {E : Fin m → Fin m → Module.End ℂ S}
    (hS : IsSmMod ε π S E) (W : List (Fin m × Fin m)) (w : S) :
    (((W.map (fun p => E p.1 p.2)).prod w : S) : H) =
      dsigCW ε π (W.map (fun p => single p.1 p.2 (1 : ℂ))) (w : H) := by
  induction W with
  | nil => rfl
  | cons p W ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [hS.act, ih]
    rfl
private theorem hs_single_one_le_one {m : ℕ} (a b : Fin m) : hs (single a b (1 : ℂ)) ≤ 1 := by
  simp only [hs, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp
end PositivityTheory.UnitaryDecomposition.Com
end
end

set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.DSIC Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
namespace PositivityTheory.UnitaryDecomposition.Com
theorem _root_.solution (hW : WordBd) : Comat := by
  unfold Comat ForPairs
  intro n ε lam ε' mu B e H H' _ _ _ _ _ _ π σ ν hν hF hP hπ hσ X s hs
  obtain ⟨S, E, hS⟩ := hSmMod (n + 1) ε H π (show PI.UpqRep.IsDS ε lam π from hπ).2.2.1
  obtain ⟨S', E', hS'⟩ := hSmMod n ε' H' σ (show PI.UpqRep.IsDS ε' mu σ from hσ).2.2.1
  obtain ⟨i, c0, hc0, hform⟩ := exists_norm_le_one_p_eq_smul_Th hP.hc hπ hS X hs
  have hn2 := hP.two
  have hB : (n : ℝ) ≤ 2 * B := spread hP.hc hP.bd
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hB1 : 1 ≤ B := by linarith
  have hK1 : (1 : ℝ) ≤ 8 * ((n : ℝ) + 1) * B := by nlinarith
  refine ⟨?_, ?_⟩
  · intro v hv l c
    have hGap : Formalism.QuantumDeterminants.GapAtLeast ε lam (100 * ((n + 1 : ℕ) : ℝ) ^ 3) := by
      intro a b hab
      refine le_trans ?_ (hP.gap a b hab)
      have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by positivity
      push_cast
      linarith
    obtain ⟨hsm, hwb⟩ := hW (n + 1) ε lam B H π (by omega) hP.hc hπ hP.bd hGap v hv
    let vs : S := ⟨v, (hS.mem v).2 hsm⟩
    have hx : (fun l' => ((Pi.single l vs : Fin (n + 1) → S) l' : H)) = Pi.single l v := by
      funext l'
      by_cases h : l' = l
      · subst h
        simp [vs]
      · simp [h]
    have h1 := hform (Pi.single l vs) c
    rw [hx, th_single] at h1
    rw [h1, norm_smul, Submodule.coe_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    set M : ℝ := 8 * √((n + 1 : ℕ) : ℝ) * (B + n) with hMdef
    have hM : ∀ W : List (Fin (n + 1) × Fin (n + 1)), W.length ≤ n →
        ‖(W.map (fun p => E p.1 p.2)).prod vs‖ ≤ M ^ W.length * ‖vs‖ := by
      intro W hWl
      have h3 := hwb n (W.map (fun p => single p.1 p.2 (1 : ℂ))) (by simpa using hWl)
        (by
          simp only [List.mem_map]
          rintro _ ⟨p, _, rfl⟩
          exact hs_single_one_le_one p.1 p.2)
      rw [List.length_map] at h3
      show ‖(((W.map (fun p => E p.1 p.2)).prod vs : S) : H)‖ ≤ M ^ W.length * ‖v‖
      rw [list_prod_E_apply_eq_dsigCW hS W vs]
      exact h3
    have hR : ∀ k : Fin n, ‖-((lam i : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2) - ((k : ℕ) : ℂ)‖ ≤ 4 * B := by
      intro k
      have he : -((lam i : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2) - ((k : ℕ) : ℂ)
          = ((-lam i + (n : ℝ) / 2 - (k : ℕ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [he, Complex.norm_real, Real.norm_eq_abs]
      have hk : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast k.2.le
      have hk0 : (0 : ℝ) ≤ (k : ℕ) := by positivity
      have h2 := hP.bd i
      rw [abs_le] at h2 ⊢
      constructor <;> nlinarith
    have hq : ‖((qminor E l.succAbove c.succAbove (-((lam i : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2)) vs : S) : H)‖
        ≤ (n.factorial : ℝ) * ((4 * B + M) ^ n * ‖v‖) :=
      qminor_bd (t := n) (by linarith) (by positivity) hM l.succAbove c.succAbove _ hR
    set K : ℝ := 8 * ((n : ℝ) + 1) * B with hKdef
    have hsq : √((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by push_cast; nlinarith⟩
    have hM3 : M ≤ 3 * K := by
      rw [hMdef, hKdef]
      have h0 : (0 : ℝ) ≤ B + n := by positivity
      have h5 : B + n ≤ 3 * B := by linarith
      calc 8 * √((n + 1 : ℕ) : ℝ) * (B + n) ≤ 8 * ((n : ℝ) + 1) * (3 * B) := by
            apply mul_le_mul (by linarith) h5 h0 (by positivity)
        _ = 3 * (8 * ((n : ℝ) + 1) * B) := by ring
    have hK24 : 24 * B ≤ K := by rw [hKdef]; nlinarith
    have h4 : 4 * B + M ≤ K ^ 2 := by nlinarith
    have hfact : (n.factorial : ℝ) ≤ K ^ n := by
      calc (n.factorial : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
        _ = (n : ℝ) ^ n := by push_cast; ring
        _ ≤ K ^ n := pow_le_pow_left₀ (by positivity) (by nlinarith) n
    calc ‖c0‖ * _ ≤ 1 * ((n.factorial : ℝ) * ((4 * B + M) ^ n * ‖v‖)) :=
          mul_le_mul hc0 hq (norm_nonneg _) zero_le_one
      _ = ((n.factorial : ℝ) * (4 * B + M) ^ n) * ‖v‖ := by ring
      _ ≤ K ^ (4 * (n + 1)) * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
        have hM0 : 0 ≤ M := by positivity
        calc (n.factorial : ℝ) * (4 * B + M) ^ n ≤ K ^ n * (K ^ 2) ^ n :=
              mul_le_mul hfact (pow_le_pow_left₀ (by positivity) h4 n) (by positivity) (by positivity)
          _ = K ^ (3 * n) := by rw [← pow_mul, ← pow_add]; ring_nf
          _ ≤ K ^ (4 * (n + 1)) := pow_le_pow_right₀ hK1 (by omega)
  · refine ⟨c0 * ∏ j : Fin n, (-((lam i : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2) + ((mu j : ℂ) - ((n : ℂ) - 1) / 2)), ?_, ?_⟩
    · rw [norm_mul, norm_prod]
      have hprod : ∏ j : Fin n, ‖-((lam i : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2) + ((mu j : ℂ) - ((n : ℂ) - 1) / 2)‖
          ≤ (8 * ((n : ℝ) + 1) * B) ^ n := by
        calc _ ≤ ∏ j : Fin n, (8 * ((n : ℝ) + 1) * B) := by
              apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
              intro j _
              have he : -((lam i : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2) + ((mu j : ℂ) - ((n : ℂ) - 1) / 2)
                  = ((mu j - lam i + 1 / 2 : ℝ) : ℂ) := by
                push_cast
                ring
              rw [he, Complex.norm_real, Real.norm_eq_abs]
              have h1 := hP.bd i
              have h2 := hP.bd' j
              rw [abs_le] at h1 h2 ⊢
              constructor <;> nlinarith
          _ = _ := by simp
      calc ‖c0‖ * _ ≤ 1 * (8 * ((n : ℝ) + 1) * B) ^ n :=
            mul_le_mul hc0 hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ ≤ _ := by
          rw [one_mul]
          exact pow_le_pow_right₀ hK1 (Nat.le_succ n)
    · intro P hPI η hη
      have hηS : η ∈ S := (hS.mem η).2 hη
      let ηs : S := ⟨η, hηS⟩
      have hx : (fun l => ((Pi.single (zi e) ηs : Fin (n + 1) → S) l : H)) = Pi.single (zi e) η := by
        funext l
        by_cases h : l = zi e
        · subst h
          simp [ηs]
        · simp [h]
      have h1 := hform (Pi.single (zi e) ηs) (zi e)
      rw [hx, th_single] at h1
      rw [h1]
      have hpow : ((-1 : ℂ) ^ ((zi e : ℕ) + (zi e : ℕ))) = 1 := by
        rw [← two_mul, pow_mul]
        simp
      rw [hpow, one_smul]
      have hι : Function.Injective (fun a : Fin n => e (Sum.inl a)) :=
        fun a b h => Sum.inl_injective (e.injective h)
      have hιz : ∀ a : Fin n, e (Sum.inl a) ≠ zi e := fun a h => by
        have := e.injective h
        simp at this
      rw [corner hS.gl (zi e) _ hι hιz]
      have hPS : ∀ w : S, P w ∈ S' := fun w => (hS'.mem _).2 (smooth_map hF hPI ((hS.mem _).1 w.2))
      let f : S →ₗ[ℂ] S' := LinearMap.codRestrict S' (P.toLinearMap ∘ₗ S.subtype) hPS
      have hf : ∀ w : S, ((f w : S') : H') = P w := fun w => rfl
      have hcomm : ∀ (a b : Fin n) (w : S),
          f (E (e (Sum.inl a)) (e (Sum.inl b)) w) = E' a b (f w) := by
        intro a b w
        apply Subtype.ext
        rw [hf, hS'.act, hf, hS.act, ← blk_single]
        exact dsigC_map hF hPI (fun Xm hXm => (hS.real Xm hXm w).differentiableAt) (single a b 1)
      have hqi := qdet_int (E := fun a b => E (e (Sum.inl a)) (e (Sum.inl b))) f hcomm
        (-((lam i : ℂ) - (((n + 1 : ℕ) : ℂ) - 1) / 2)) ηs
      rw [cap_of hP.hc' hσ hS'] at hqi
      rw [map_smul, ← hf, hqi, Submodule.coe_smul, hf, smul_smul]
end PositivityTheory.UnitaryDecomposition.Com
