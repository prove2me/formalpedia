-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.dominated_L2_truncation_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:20:07.754774+00:00
-- url     : https://prove2.me/submissions/e631c157-700c-4b74-b51a-5243a63fa01e

import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Theorems.hex_80.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_sub_le
import Theorems.hex_90.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_congr_GV
import Theorems.hex_a8.hex_40.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_Gpow_le
import Theorems.hex_3a.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_lint_le
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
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
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ee.hex_e5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_mono_A
import Theorems.hex_32.hex_4f.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_CCle_mono_m
import Theorems.hex_d5.hex_9f.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_sInCC_mono
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_7f.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutBP_ew_integrable
import Theorems.hex_e6.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutBP_inCC_Gpow_smul
import Theorems.hex_2a.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutBP_jdCCLowerQ
import Theorems.hex_ee.hex_48.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_arith_ab
import Theorems.hex_86.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_arith_d
import Theorems.hex_9c.hex_79.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_arith_low
import Theorems.hex_bc.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_arith_thr
import Theorems.hex_c6.hex_22.Thm_Formalism_FourierDecayAlt_P_CutBP_pd_good_Gpow
import Theorems.hex_63.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutMP_class_lower_decay_holds
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_f6.hex_4a.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_mul_left
import Theorems.hex_a7.hex_d1.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_ccle_nonneg
import Theorems.hex_58.hex_b9.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_cut_ccle
import Theorems.hex_5c.hex_b7.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_psi_cd
import Theorems.hex_f0.hex_0e.Thm_Formalism_FourierDecayAlt_P_JCx2_pd_smooth_smul
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_4a.hex_e3.Thm_Formalism_FourierDecayAlt_P_PBE_cut_eq
import Theorems.hex_ef.hex_ce.Thm_Formalism_FourierDecayAlt_P_PBE_opApply_sub
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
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
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_66.hex_39.Thm_Formalism_FourierDecayAlt_P_TBBx4_ew_nonneg
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1600000
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution : DominatedL2TruncationBound := by
  intro Cb C₁
  refine ⟨max C₁ 0 + 21, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ N hH Th hTh
  obtain ⟨-, -, hfck, hf, hA, hN⟩ := hH
  obtain ⟨-, -, hgc, hord⟩ := hTh
  have hk : 2 ≤ P.k := p.hl.2.2
  have hr0 : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _
  have hk2 : (2 : ℝ) ≤ P.k := by exact_mod_cast hk
  have hnD : CutMP.nDim P.k P.r = 2 * (P.r : ℝ) + P.k + 1 := by unfold CutMP.nDim; push_cast; ring
  rw [hnD] at hgc hord
  have hx1 : 1 ≤ 2 * (P.r : ℝ) + P.k + 1 := by linarith
  have hR1 : 1 ≤ (P.r : ℝ) + 1 := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hC₁ : 0 ≤ C₁ := by
    by_contra h
    push Not at h
    have hp : 0 < (2 * (P.r : ℝ) + P.k + 1) * ((N : ℝ) + 1) := by positivity
    have h1 : C₁ * (2 * (P.r : ℝ) + P.k + 1) * ((N : ℝ) + 1) < 0 := by
      have := mul_neg_of_neg_of_pos h hp
      linarith [this, show C₁ * (2 * (P.r : ℝ) + P.k + 1) * ((N : ℝ) + 1) =
        C₁ * ((2 * (P.r : ℝ) + P.k + 1) * ((N : ℝ) + 1)) by ring]
    have h2 : (0 : ℝ) ≤ (B.opOrder Th : ℝ) := Nat.cast_nonneg _
    linarith
  have hd0 : 0 ≤ C₁ * ((P.r : ℝ) + 1) * (2 * (P.r : ℝ) + P.k + 1) * ((N : ℝ) + 1) := by positivity
  obtain ⟨-, hcc1⟩ := Formalism.FourierDecayAlt.P.CutMP.class_lower_decay_holds P.k P.r Wp Wq Th _ A₀ hd0 hgc f hfck hf
  have hcc2 := inCC_Gpow_smul p.T.base.z p.T.base.z' p₀ hcc1
  obtain ⟨bf, hbf⟩ := hf (5 + B.opOrder Th)
  have hbf0 : 0 ≤ bf := JCx2.pd_ccle_nonneg hbf
  obtain ⟨Kp, hKp0, hKp⟩ := JCx2.pd_cut_ccle (k := P.k) (r := P.r) (E := Wq →L[ℂ] Wp) (5 + B.opOrder Th)
  obtain ⟨KT, hKT0, hKT⟩ := jdCCLowerQ Th _ (A₀ - 1) hd0 hgc 5
  set d : ℝ := C₁ * ((P.r : ℝ) + 1) * (2 * (P.r : ℝ) + P.k + 1) * ((N : ℝ) + 1) with hd
  set q₀ : ℝ := (((2 * P.r + 2) * p₀ : ℕ) : ℝ) with hq₀
  have hq0 : 0 ≤ q₀ := Nat.cast_nonneg _
  set x : ℝ := 2 * (P.r : ℝ) + P.k + 1 with hx
  set R : ℝ := (P.r : ℝ) + 1 with hR
  have hS : 0 ≤ R ^ 4 * (N * x ^ 2 + x ^ 3) := by positivity
  have hbig : (C₁ + 21) * (R ^ 4 * (N * x ^ 2 + x ^ 3)) ≤ A₀ - q₀ := by
    have hA' : (max C₁ 0 + 21) * (R ^ 4 * (N * x ^ 2 + x ^ 3)) ≤ A₀ - q₀ := by
      rw [← mul_assoc]; exact hA
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C₁ 0]) hS) hA'
  have hdle := nf_arith_d C₁ R x N hC₁ hR1 hx1 hN0
  have hlow0 := nf_arith_low R x N hR1 hx1 hN0
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
  have hRx : 1 ≤ R * x ^ 3 := by nlinarith
  set A₃ : ℝ := A₀ - q₀ - d - 1 with hA₃
  have hlow : 20 * (R * x ^ 3) ≤ A₃ := by
    have e : (C₁ + 21) * (R ^ 4 * (N * x ^ 2 + x ^ 3)) =
        C₁ * (R ^ 4 * (N * x ^ 2 + x ^ 3)) + 21 * (R ^ 4 * (N * x ^ 2 + x ^ 3)) := by ring
    have hdd : d = C₁ * R * x * (N + 1) := rfl
    linarith
  have hab := nf_arith_ab (P.r : ℝ) (P.k : ℝ) hr0 hk2
  have hthr := nf_arith_thr R x hR1 hx1
  have hAB_le : ∀ A : ℝ, A₃ ≤ A → B.AB P.k P.r ≤ A := by
    intro A hA2
    unfold B.AB
    linarith
  have hThr : ∀ A : ℝ, A₃ ≤ A → JF.TransportedAlt P.k P.r A 0 := by
    intro A hA2
    unfold JF.TransportedAlt
    rw [lt_div_iff₀ (by positivity)]
    have e : (((2 * P.r + P.k + 1 : ℕ) : ℝ)) = x := by simp only [hx]; push_cast; ring
    rw [e]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    linarith
  have hA3le : A₃ ≤ A₀ - 1 - d := by linarith
  have hA3X : A₃ ≤ A₀ - d := by linarith
  have hA3X' : A₃ ≤ A₀ - d - q₀ := by linarith

  set ψ : ℕ → B.Mat P.k P.r → (Wq →L[ℂ] Wp) := fun m g => JCx2.pdPsi ((m : ℝ) + 1) g • f g with hψ
  have hψc : ∀ m : ℕ, B.CCle (A₀ - 1) (5 + B.opOrder Th) (ψ m) (Kp * bf / ((m : ℝ) + 1)) := fun m =>
    hKp _ (by positivity) A₀ f bf hbf
  have hψs : ∀ m : ℕ, B.CkOn ⊤ (B.GV P.k P.r) (ψ m) := fun m => JCx2.pd_smooth_smul (JCx2.pd_psi_cd _) hfck
  have hYc : ∀ m : ℕ, B.CCle (A₀ - 1 - d) 5 (B.opApply Th (ψ m)) (KT * (Kp * bf / ((m : ℝ) + 1))) := fun m =>
    hKT (ψ m) _ (hψs m) (hψc m)
  obtain ⟨KG, hKG0, hKG⟩ := (pd_good_Gpow (Wp := Wp) (Wq := Wq) p.T.base.z p.T.base.z' p₀).2 A₃ 5
  have e3 : A₃ + q₀ = A₀ - 1 - d := by rw [hA₃]; ring
  have hY'c : ∀ m : ℕ, B.CCle A₃ 5 (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) •
      B.opApply Th (ψ m) g) (KG * (KT * (Kp * bf / ((m : ℝ) + 1)))) := by
    intro m
    have h1 := hYc m
    rw [← e3] at h1
    exact hKG _ _ h1
  obtain ⟨C3, hC30, hC3⟩ := ew_lint_le p (hAB_le A₃ le_rfl) (hThr A₃ le_rfl)

  have aeE : ∀ (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A : ℝ), A₃ ≤ A → (∀ j : ℕ, j ≤ 5 → B.InCC A j H) →
      AEMeasurable (fun c : Fin (P.r + 1) → ℂ =>
        ENNReal.ofReal (TBB.Ew p (fun _ => 1) H (P.r + 1) [] (TBB.bigPt P.r c))) :=
    fun H A hA hH => (ew_integrable p (hAB_le A hA) (hThr A hA) hH).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have intX := ew_integrable p (hAB_le _ hA3X) (hThr _ hA3X) (fun j _ => hcc1 j)
  have intX' := ew_integrable p (hAB_le _ hA3X') (hThr _ hA3X') (fun j _ => hcc2 j)
  have aeX := intX.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have aeX' := intX'.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have aeY : ∀ m : ℕ, AEMeasurable (fun c : Fin (P.r + 1) → ℂ =>
      ENNReal.ofReal (TBB.Ew p (fun _ => 1) (B.opApply Th (ψ m)) (P.r + 1) [] (TBB.bigPt P.r c))) := fun m =>
    aeE _ A₃ le_rfl fun j hj => ⟨_, Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_A hA3le (Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_m hj (hYc m))⟩
  have aeY' : ∀ m : ℕ, AEMeasurable (fun c : Fin (P.r + 1) → ℂ =>
      ENNReal.ofReal (TBB.Ew p (fun _ => 1) (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) •
        B.opApply Th (ψ m) g) (P.r + 1) [] (TBB.bigPt P.r c))) := fun m =>
    aeE _ A₃ le_rfl fun j hj => ⟨_, Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_m hj (hY'c m)⟩
  set T : ℕ → (Fin (P.r + 1) → ℂ) → ℝ≥0∞ := fun m c =>
    ENNReal.ofReal (TBB.Ew p (fun _ => 1) (B.opApply Th (ψ m)) (P.r + 1) [] (TBB.bigPt P.r c)) +
      ENNReal.ofReal (TBB.Ew p (fun _ => 1) (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) •
        B.opApply Th (ψ m) g) (P.r + 1) [] (TBB.bigPt P.r c)) with hTdef
  have aeT : ∀ m, AEMeasurable (T m) := fun m => (aeY m).add (aeY' m)

  set a : ℝ := KT * (Kp * bf) with ha
  set M : ℝ := C3 * a ^ 2 + C3 * KG ^ 2 * a ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hT_le : ∀ m : ℕ, ∫⁻ c, T m c ≤ ENNReal.ofReal (M * (1 / ((m : ℝ) + 1) ^ 2)) := by
    intro m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have i1 := hC3 (B.opApply Th (ψ m)) _ ⟨_, Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_A hA3le (hYc m)⟩
      (Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_A hA3le (Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_m (by norm_num) (hYc m)))
    have i2 := hC3 _ _ ⟨_, hY'c m⟩ (Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_m (by norm_num) (hY'c m))
    rw [hTdef]
    simp only
    rw [lintegral_add_right' _ (aeY' m)]
    refine le_trans (add_le_add i1 i2) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq
    congr 1
    rw [hM, ha]
    field_simp
  have hs : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  set Hn : (Fin (P.r + 1) → ℂ) → ℝ≥0∞ := fun c =>
    ENNReal.ofReal (TBB.Ew p (fun _ => 1) (B.opApply Th f) (P.r + 1) [] (TBB.bigPt P.r c)) +
      ENNReal.ofReal (TBB.Ew p (fun _ => 1) (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) •
        B.opApply Th f g) (P.r + 1) [] (TBB.bigPt P.r c)) + ∑' m, T m c with hHn
  have aeHn : AEMeasurable Hn := (aeX.add aeX').add (AEMeasurable.tsum aeT)
  have hfin : ∫⁻ c, Hn c ≠ ∞ := by
    rw [hHn]
    simp only
    rw [lintegral_add_right' _ (AEMeasurable.tsum aeT), lintegral_tsum aeT, lintegral_add_right' _ aeX']
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨intX.lintegral_lt_top.ne, intX'.lintegral_lt_top.ne⟩, ?_⟩
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hT_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hM0 (by positivity)) (hs.mul_left M)]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun c => 2 * (Hn c).toReal, (integrable_toReal_of_lintegral_ne_top aeHn hfin).const_mul 2, fun n => ?_⟩
  filter_upwards [ae_lt_top' aeHn hfin] with c hc
  have hfn : ∀ g ∈ B.GV P.k P.r, B.opApply Th (fun g => cutN P.k P.r n g • f g) g =
      B.opApply Th f g - B.opApply Th (ψ n) g := by
    intro g hg
    have e : (fun g => cutN P.k P.r n g • f g) = fun g => f g - ψ n g := by
      funext g'
      rw [PBE.cut_eq (fun n g => cutN P.k P.r n g) (fun n g => rfl) n g']
      simp only [hψ, sub_smul, one_smul]
    rw [e]
    exact PBE.opApply_sub Th hfck (hψs n) g hg
  rw [ew_congr_GV p hfn c]
  have hX0 : B.InCC A₃ 0 (B.opApply Th f) := Formalism.FourierDecayAlt.P.BetaSesquilinearity.sInCC_mono hA3X le_rfl (hcc1 0)
  have hY0 : B.InCC A₃ 0 (B.opApply Th (ψ n)) :=
    ⟨_, Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_A hA3le (Formalism.FourierDecayAlt.P.BetaSesquilinearity.CCle_mono_m (Nat.zero_le 5) (hYc n))⟩
  have hXY := ew_sub_le p (hThr A₃ le_rfl) hX0 hY0 c
  have gX := ew_Gpow_le p (B.opApply Th f) p₀ N c
  have gY := ew_Gpow_le p (B.opApply Th (ψ n)) p₀ N c
  have n1 := TBBx4.ew_nonneg p (B.opApply Th f) (TBB.bigPt P.r c)
  have n2 := TBBx4.ew_nonneg p (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) • B.opApply Th f g)
    (TBB.bigPt P.r c)
  have n3 := TBBx4.ew_nonneg p (B.opApply Th (ψ n)) (TBB.bigPt P.r c)
  have n4 := TBBx4.ew_nonneg p (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) •
    B.opApply Th (ψ n) g) (TBB.bigPt P.r c)
  have hGn : 0 ≤ ‖TBB.Gp p (TBB.bigPt P.r c)‖ ^ (2 * p₀ - N) := by positivity
  have hle : ENNReal.ofReal (TBB.Ew p (fun _ => 1) (B.opApply Th f) (P.r + 1) [] (TBB.bigPt P.r c) +
      TBB.Ew p (fun _ => 1) (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) • B.opApply Th f g)
        (P.r + 1) [] (TBB.bigPt P.r c) +
      (TBB.Ew p (fun _ => 1) (B.opApply Th (ψ n)) (P.r + 1) [] (TBB.bigPt P.r c) +
        TBB.Ew p (fun _ => 1) (fun g => ((Gf P.k P.r p.T.base.z p.T.base.z' g ^ p₀ : ℝ) : ℂ) •
          B.opApply Th (ψ n) g) (P.r + 1) [] (TBB.bigPt P.r c))) ≤ Hn c := by
    rw [ENNReal.ofReal_add (add_nonneg n1 n2) (add_nonneg n3 n4), ENNReal.ofReal_add n1 n2,
      ENNReal.ofReal_add n3 n4, hHn]
    exact add_le_add le_rfl (ENNReal.le_tsum (f := fun m => T m c) n)
  have hle' := ENNReal.toReal_mono hc.ne hle
  rw [ENNReal.toReal_ofReal (add_nonneg (add_nonneg n1 n2) (add_nonneg n3 n4))] at hle'
  calc ‖TBB.Gp p (TBB.bigPt P.r c)‖ ^ (2 * p₀ - N) *
        TBB.Ew p (fun _ => 1) (fun g => B.opApply Th f g - B.opApply Th (ψ n) g) (P.r + 1) [] (TBB.bigPt P.r c)
      ≤ ‖TBB.Gp p (TBB.bigPt P.r c)‖ ^ (2 * p₀ - N) *
        (2 * TBB.Ew p (fun _ => 1) (B.opApply Th f) (P.r + 1) [] (TBB.bigPt P.r c) +
          2 * TBB.Ew p (fun _ => 1) (B.opApply Th (ψ n)) (P.r + 1) [] (TBB.bigPt P.r c)) :=
        mul_le_mul_of_nonneg_left hXY hGn
    _ = 2 * (‖TBB.Gp p (TBB.bigPt P.r c)‖ ^ (2 * p₀ - N) *
          TBB.Ew p (fun _ => 1) (B.opApply Th f) (P.r + 1) [] (TBB.bigPt P.r c)) +
        2 * (‖TBB.Gp p (TBB.bigPt P.r c)‖ ^ (2 * p₀ - N) *
          TBB.Ew p (fun _ => 1) (B.opApply Th (ψ n)) (P.r + 1) [] (TBB.bigPt P.r c)) := by ring
    _ ≤ 2 * (Hn c).toReal := by linarith
end Formalism.FourierDecayAlt.P.CutBP
