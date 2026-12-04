-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRateSplit.germ_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:20.751418+00:00
-- url     : https://prove2.me/submissions/630bd425-9495-44ef-9308-efc1995d4daf

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_b8.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactRoots
import Theorems.hex_51.hex_7e.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_norm_psi_one
import Theorems.hex_4e.hex_f0.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_isCompact_roots
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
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
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_00.hex_4c.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_lastBlock_decay
import Theorems.hex_fc.hex_b1.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_omLong_continuousOn
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_82.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M1
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_b1.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_starC
import Theorems.hex_2a.hex_07.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_decayAll_of_cls
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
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
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_1b.hex_9d.Thm_Formalism_FourierDecayAlt_P_germ_expansion_top_level
import Theorems.hex_0d.hex_1e.Thm_Formalism_FourierDecayAlt_P_mem_rootSet_iff_pow_eq
import Theorems.hex_8a.hex_b4.Thm_Formalism_FourierDecayAlt_P_scale_matching
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] Formalism.FourierDecayAlt.P.PBG.contDiff_starC
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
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
attribute [local simp] Formalism.H.dualEquiv_apply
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



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.GermRateSplit
theorem _root_.solution (m p : ℕ) (σh : Equiv.Perm (Fin p)) (dh : Fin p → ℂ) (hdh : ∀ i, dh i ≠ 0)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (Φ0 : G.Mat (p + (m + 1 + 1)) → V) (hΦ0 : PBJ.KCls Φ0)
    (l1 l2 : ℂ) (hl1 : l1 ≠ 0) (hl : l2 ^ (m + 2) = (-1) ^ (m + 3) * l1 ^ (m + 1))
    (βL : ℝ) (hψ : ∀ w : ℂ, G.psi U.betaU (l2 / l1 * w) = conj (G.psi (βL : ℂ) w))
    (K : Set ℂ) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (ρ : ℂ → ℂ → ℝ) (R0 L : ℝ)
    (hρ : ∀ x D : ℂ, x ≠ 0 → D ∈ K →
      G.OmBlock U.betaU (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) U.betaU σh dh Φ0) (l1 * x⁻¹) (x ^ (m + 1) * D) ≠ 0 →
      |ρ x D| ≤ R0 ∧ |ρ x D - 1| ≤ L * ‖x‖⁻¹ ^ (2 * (m + 1))) :
    ∃ C : ℝ, ∀ x : ℂ, x ≠ 0 → ∀ D ∈ K,
      ‖((‖l1 * x⁻¹‖ ^ ((m + 1) ^ 2) * ρ x D : ℝ) : ℂ) •
          G.OmBlock U.betaU (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) U.betaU σh dh Φ0) (l1 * x⁻¹) (x ^ (m + 1) * D) -
        ((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) D,
          (((‖l2 * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * conj (G.psi (βL : ℂ) (((m : ℂ) + 2) * z * x))) •
            G.OmLong U.betaU (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) U.betaU σh dh Φ0) (l2 * z)‖ ≤ C * ‖x‖⁻¹ := by
  classical
  set Ψ := U.PhiTop (p := p) (s := m + 1 + 1) U.betaU σh dh Φ0 with hΨ
  have hβ : U.betaU ≠ 0 := Formalism.FourierDecayAlt.P.scale_matching.2.1

  obtain ⟨C₁, C₂, hUG⟩ := Formalism.FourierDecayAlt.P.germ_expansion_top_level
  set Nr : ℝ := ((p + (m + 1 + 1) : ℕ) : ℝ) with hNr
  have hN0 : 0 < 5 * Nr := by rw [hNr]; positivity
  set A : ℝ := (C₁ : ℝ) * ((m : ℝ) + 2) ^ 2 with hA
  set E : ℝ := 5 * Nr * (|A| + 2 * Nr ^ 2 + 1) with hEdef
  have hEq : E / (5 * Nr) = |A| + 2 * Nr ^ 2 + 1 := by
    have hNr0 : Nr ≠ 0 := by intro h0; rw [h0] at hN0; simp at hN0
    rw [hEdef]; field_simp
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hE : ∀ i ≤ C₂ * (m + 2) ^ 2, A ≤ (fun _ : ℕ => E) i / (5 * ((p + (m + 1 + 1) : ℕ) : ℝ)) ∧
      2 * ((p + (m + 1 + 1) : ℕ) : ℝ) ^ 2 < (fun _ : ℕ => E) i / (5 * ((p + (m + 1 + 1) : ℕ) : ℝ)) := by
    intro i _
    simp only
    rw [← hNr, hEq]
    constructor
    · have := le_abs_self A; nlinarith [sq_nonneg Nr]
    · have := abs_nonneg A; linarith
  have hl1p : l1 ^ (m + 1) ≠ 0 := pow_ne_zero _ hl1
  set Kc : Set ℂ := (fun D => l1 ^ (m + 1) * D) '' K with hKc
  have hKcc : IsCompact Kc := hK.image (continuous_const.mul continuous_id)
  have hKc0 : (0 : ℂ) ∉ Kc := by
    rintro ⟨D, hD, hD0⟩
    rcases mul_eq_zero.1 hD0 with h | h
    · exact hl1p h
    · exact hK0 (h ▸ hD)
  obtain ⟨Cst, hC⟩ := hUG p m U.betaU hβ σh dh hdh (fun _ => E) A le_rfl hE Kc hKcc hKc0
  obtain ⟨K0, hK0d⟩ := PBJ.Asm.decayAll_of_cls Φ0 hΦ0 (C₂ * (m + 2) ^ 2) E hE0
  have hct : ∀ x : ℂ, x ≠ 0 → ∀ D : ℂ, x ^ (m + 1) * D * (l1 * x⁻¹) ^ (m + 1) = l1 ^ (m + 1) * D := by
    intro x hx D
    have hxp : x ^ (m + 1) ≠ 0 := pow_ne_zero _ hx
    rw [mul_pow, inv_pow]
    field_simp
  set B1 : ℝ := |Cst * K0| * ‖l1‖ with hB1def
  have hB1 : 0 ≤ B1 := by positivity
  have hrem : ∀ x : ℂ, x ≠ 0 → ∀ D ∈ K,
      ‖G.remainder U.betaU m (fun _ => 1) Ψ (l1 * x⁻¹) (x ^ (m + 1) * D)‖ ≤ B1 * ‖x‖⁻¹ := by
    intro x hx D hD
    have ht : l1 * x⁻¹ ≠ 0 := mul_ne_zero hl1 (inv_ne_zero hx)
    have h := hC V Φ0 K0 hK0d (l1 * x⁻¹) (x ^ (m + 1) * D) ht (by rw [hct x hx D]; exact ⟨D, hD, rfl⟩)
    rw [norm_mul, norm_inv] at h
    calc _ ≤ Cst * K0 * (‖l1‖ * ‖x‖⁻¹) := h
      _ ≤ |Cst * K0| * (‖l1‖ * ‖x‖⁻¹) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = B1 * ‖x‖⁻¹ := by rw [hB1def]; ring

  have hm2 : ((m : ℂ) + 2) ≠ 0 := by
    have h : ((m : ℂ) + 2) = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [h]; exact_mod_cast (by omega : m + 2 ≠ 0)
  have hneg : ((-1 : ℂ)) ^ (m + 3) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hl2 : l2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hl
    exact (mul_ne_zero hneg hl1p) hl.symm
  have hs : 0 < m + 2 := by omega
  have hroots : ∀ D : ℂ, G.rootSet (m + 2) ((-1) ^ (m + 3) * (l1 ^ (m + 1) * D)) =
      (G.rootSet (m + 2) D).image (fun z => l2 * z) := by
    intro D; ext ζ
    rw [Finset.mem_image, Formalism.FourierDecayAlt.P.mem_rootSet_iff_pow_eq hs]
    constructor
    · intro hζ
      refine ⟨ζ / l2, (Formalism.FourierDecayAlt.P.mem_rootSet_iff_pow_eq hs).2 ?_, by field_simp⟩
      rw [div_pow, hζ, hl]
      field_simp
    · rintro ⟨z, hz, rfl⟩
      rw [Formalism.FourierDecayAlt.P.mem_rootSet_iff_pow_eq hs] at hz
      rw [mul_pow, hl, hz]; ring
  have hmain : ∀ x : ℂ, x ≠ 0 → ∀ D : ℂ,
      G.mainTerm U.betaU m (fun _ => 1) Ψ (l1 * x⁻¹) (x ^ (m + 1) * D * (l1 * x⁻¹) ^ (m + 1)) =
        ((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) D,
          (((‖l2 * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * conj (G.psi (βL : ℂ) (((m : ℂ) + 2) * z * x))) •
            G.OmLong U.betaU (m + 1) Ψ (l2 * z) := by
    intro x hx D
    unfold G.mainTerm
    rw [hct x hx D, hroots D, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hl2 h)]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have harg : ((m : ℂ) + 2) * (l2 * z) / (l1 * x⁻¹) = l2 / l1 * (((m : ℂ) + 2) * z * x) := by
      field_simp
    rw [mul_one, harg, hψ]

  obtain ⟨KΨ, hΨc, hΨd⟩ := LastBlockContinuity.lastBlock_decay U.betaU p (m + 1 + 1) (by omega) σh dh hdh Φ0 hΦ0
    (2 * ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1)) + 1)
  have hOmc : ContinuousOn (G.OmLong U.betaU (m + 1) Ψ) {0}ᶜ :=
    LastBlockContinuity.omLong_continuousOn U.betaU (m + 1) Ψ hΨc KΨ _ (by linarith) hΨd
  set Kz : Set ℂ := {z : ℂ | z ^ (m + 2) ∈ K} with hKz
  have hKzc : IsCompact Kz := isCompact_roots (m + 2) hs K hK
  have hKz0 : ∀ z ∈ Kz, z ≠ 0 := by
    intro z hz h0
    rw [hKz, Set.mem_ofPred_eq, h0, zero_pow (by omega)] at hz
    exact hK0 hz
  have hfc : ContinuousOn (fun z : ℂ => ‖l2 * z‖ ^ ((m + 1) ^ 2) * ‖G.OmLong U.betaU (m + 1) Ψ (l2 * z)‖) Kz := by
    refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
    refine ContinuousOn.norm ?_
    refine hOmc.comp (Continuous.continuousOn (by fun_prop)) fun z hz => ?_
    exact mul_ne_zero hl2 (hKz0 z hz)
  obtain ⟨M1, hM1⟩ := hKzc.exists_bound_of_continuousOn hfc
  set M : ℝ := ((m : ℝ) + 2) * max M1 0 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hmb : ∀ x : ℂ, ∀ D ∈ K, ‖((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) D,
      (((‖l2 * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * conj (G.psi (βL : ℂ) (((m : ℂ) + 2) * z * x))) •
        G.OmLong U.betaU (m + 1) Ψ (l2 * z)‖ ≤ M := by
    intro x D hD
    have hterm : ∀ z ∈ G.rootSet (m + 2) D, ‖(((‖l2 * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) *
        conj (G.psi (βL : ℂ) (((m : ℂ) + 2) * z * x))) • G.OmLong U.betaU (m + 1) Ψ (l2 * z)‖ ≤ max M1 0 := by
      intro z hz
      have hzK : z ∈ Kz := by
        show z ^ (m + 2) ∈ K
        rw [(Formalism.FourierDecayAlt.P.mem_rootSet_iff_pow_eq hs).1 hz]
        exact hD
      rw [norm_smul, norm_mul, Complex.norm_conj, norm_psi_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have := hM1 z hzK
      rw [Real.norm_eq_abs] at this
      exact le_trans (le_trans (le_abs_self _) this) (le_max_left _ _)
    have hcard : ((G.rootSet (m + 2) D).card : ℝ) ≤ (m : ℝ) + 2 := by
      have h1 : (G.rootSet (m + 2) D).card ≤ m + 2 :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots (m + 2) D)
      exact_mod_cast h1
    have hsum := norm_sum_le_of_le (G.rootSet (m + 2) D) hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    rw [norm_smul, norm_inv]
    have hn2 : ‖((m : ℂ) + 2)‖ = (m : ℝ) + 2 := by
      have h : ((m : ℂ) + 2) = (((m : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hn2]
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    calc ((m : ℝ) + 2)⁻¹ * ‖∑ z ∈ G.rootSet (m + 2) D, _‖
        ≤ 1 * (((m : ℝ) + 2) * max M1 0) := by
          apply mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) _ (norm_nonneg _) zero_le_one
          exact hsum.trans (mul_le_mul_of_nonneg_right hcard (le_max_right _ _))
      _ = M := by rw [one_mul]

  refine ⟨B1 + (|L| + |R0| + 1) * (B1 + M), fun x hx D hD => ?_⟩
  set X : V := ((‖l1 * x⁻¹‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) • G.OmBlock U.betaU (m + 1) Ψ (l1 * x⁻¹) (x ^ (m + 1) * D)
    with hX
  set main : V := ((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) D,
      (((‖l2 * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * conj (G.psi (βL : ℂ) (((m : ℂ) + 2) * z * x))) •
        G.OmLong U.betaU (m + 1) Ψ (l2 * z) with hmaindef
  have hXm : ‖X - main‖ ≤ B1 * ‖x‖⁻¹ := by
    have h := hrem x hx D hD
    unfold G.remainder at h
    rw [hmain x hx D] at h
    exact h
  have hmM : ‖main‖ ≤ M := hmb x D hD
  have hexpr : ((‖l1 * x⁻¹‖ ^ ((m + 1) ^ 2) * ρ x D : ℝ) : ℂ) •
      G.OmBlock U.betaU (m + 1) Ψ (l1 * x⁻¹) (x ^ (m + 1) * D) = ((ρ x D : ℝ) : ℂ) • X := by
    rw [hX, smul_smul]; push_cast; ring_nf
  rw [hexpr]
  set y : ℝ := ‖x‖⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  have hC0 : 0 ≤ (|L| + |R0| + 1) * (B1 + M) := by positivity
  by_cases hOm : G.OmBlock U.betaU (m + 1) Ψ (l1 * x⁻¹) (x ^ (m + 1) * D) = 0
  · have hX0 : X = 0 := by rw [hX, hOm, smul_zero]
    rw [hX0, smul_zero]
    rw [hX0] at hXm
    calc ‖0 - main‖ ≤ B1 * y := hXm
      _ ≤ (B1 + (|L| + |R0| + 1) * (B1 + M)) * y := mul_le_mul_of_nonneg_right (by linarith) hy0
  · obtain ⟨hR, hLb⟩ := hρ x D hx hD hOm
    have key : ((ρ x D : ℝ) : ℂ) • X - main = (X - main) + ((ρ x D - 1 : ℝ) : ℂ) • X := by
      push_cast; rw [sub_smul, one_smul]; abel
    rw [key]
    have hXb : ‖X‖ ≤ B1 * y + M := by
      calc ‖X‖ = ‖(X - main) + main‖ := by rw [sub_add_cancel]
        _ ≤ ‖X - main‖ + ‖main‖ := norm_add_le _ _
        _ ≤ B1 * y + M := add_le_add hXm hmM
    have hsc : ‖((ρ x D - 1 : ℝ) : ℂ) • X‖ = |ρ x D - 1| * ‖X‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have htri := norm_add_le (X - main) (((ρ x D - 1 : ℝ) : ℂ) • X)
    rw [hsc] at htri
    have hR0 : 0 ≤ R0 := le_trans (abs_nonneg _) hR
    by_cases hx1 : 1 ≤ ‖x‖
    · have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ hx1
      have hpow : y ^ (2 * (m + 1)) ≤ y := by
        calc y ^ (2 * (m + 1)) ≤ y ^ 1 := pow_le_pow_of_le_one hy0 hy1 (by omega)
          _ = y := pow_one y
      have h1 : |ρ x D - 1| ≤ |L| * y := by
        calc |ρ x D - 1| ≤ L * y ^ (2 * (m + 1)) := hLb
          _ ≤ |L| * y ^ (2 * (m + 1)) := mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
          _ ≤ |L| * y := mul_le_mul_of_nonneg_left hpow (abs_nonneg L)
      have h2 : ‖X‖ ≤ B1 + M := by
        have : B1 * y ≤ B1 := mul_le_of_le_one_right hB1 hy1
        linarith
      have h3 : |ρ x D - 1| * ‖X‖ ≤ |L| * y * (B1 + M) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      calc ‖(X - main) + ((ρ x D - 1 : ℝ) : ℂ) • X‖ ≤ ‖X - main‖ + |ρ x D - 1| * ‖X‖ := htri
        _ ≤ B1 * y + |L| * y * (B1 + M) := add_le_add hXm h3
        _ = B1 * y + (|L| * (B1 + M)) * y := by ring
        _ ≤ B1 * y + ((|L| + |R0| + 1) * (B1 + M)) * y := by
          have : |L| * (B1 + M) ≤ (|L| + |R0| + 1) * (B1 + M) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg R0]) (by positivity)
          linarith [mul_le_mul_of_nonneg_right this hy0]
        _ = (B1 + (|L| + |R0| + 1) * (B1 + M)) * y := by ring
    · push Not at hx1
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hy1 : 1 ≤ y := by rw [hy]; exact (one_le_inv₀ hxpos).2 hx1.le
      have h1 : |ρ x D - 1| ≤ |R0| + 1 := by
        have hr := abs_le.1 hR
        have hR' := le_abs_self R0
        exact abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have h2 : ‖X‖ ≤ (B1 + M) * y := by
        have : M ≤ M * y := le_mul_of_one_le_right hM0 hy1
        calc ‖X‖ ≤ B1 * y + M := hXb
          _ ≤ B1 * y + M * y := by linarith
          _ = (B1 + M) * y := by ring
      have h3 : |ρ x D - 1| * ‖X‖ ≤ (|R0| + 1) * ((B1 + M) * y) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      calc ‖(X - main) + ((ρ x D - 1 : ℝ) : ℂ) • X‖ ≤ ‖X - main‖ + |ρ x D - 1| * ‖X‖ := htri
        _ ≤ B1 * y + (|R0| + 1) * ((B1 + M) * y) := add_le_add hXm h3
        _ = B1 * y + ((|R0| + 1) * (B1 + M)) * y := by ring
        _ ≤ B1 * y + ((|L| + |R0| + 1) * (B1 + M)) * y := by
          have : (|R0| + 1) * (B1 + M) ≤ (|L| + |R0| + 1) * (B1 + M) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg L]) (by positivity)
          linarith [mul_le_mul_of_nonneg_right this hy0]
        _ = (B1 + (|L| + |R0| + 1) * (B1 + M)) * y := by ring
end Formalism.FourierDecayAlt.P.GermRateSplit
