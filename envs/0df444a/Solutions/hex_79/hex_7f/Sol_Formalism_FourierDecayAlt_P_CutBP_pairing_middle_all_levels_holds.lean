-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.pairing_middle_all_levels_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:53:11.869136+00:00
-- url     : https://prove2.me/submissions/2817a81c-e852-4e85-abb1-8fae874831d2

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Definitions.hex_60.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyReal
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_ad.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolPair
import Theorems.hex_06.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutBP_fold_lin
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_form_linear_left
import Theorems.hex_51.hex_66.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_form_conj_linear_right
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_e0.hex_37.Thm_CCRuleCW_good_mono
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
import Theorems.hex_dc.hex_12.Thm_Formalism_FourierDecayAlt_P_CutBP_ckOn_fpm
import Theorems.hex_0c.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutBP_inCC_fpm_id
import Theorems.hex_59.hex_96.Thm_Formalism_FourierDecayAlt_P_CutBP_isCut0_midCut
import Theorems.hex_32.hex_19.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_beta_conj
import Theorems.hex_de.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_beta_form_congr_holds
import Theorems.hex_ea.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_bound_aux
import Theorems.hex_7c.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capAdjInt_of_scalar
import Theorems.hex_8e.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capAdj_of_int
import Theorems.hex_ee.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capacity_adjoint_scalar
import Theorems.hex_df.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capacity_theta_facts
import Theorems.hex_25.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_coefficient_vector_commutation
import Theorems.hex_df.hex_80.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_coefficient_vector_congr
import Theorems.hex_7f.hex_a0.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_coefficient_vector_in_class
import Theorems.hex_4c.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_coefficient_vector_smoothness
import Theorems.hex_5b.hex_68.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_coefficient_vector_support
import Theorems.hex_b0.hex_98.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_fold_adj
import Theorems.hex_21.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_fold_good
import Theorems.hex_f9.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_fold_rev
import Theorems.hex_5c.hex_85.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_good_mono
import Theorems.hex_63.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_inCC_mono
import Theorems.hex_48.hex_cd.Thm_Formalism_FourierDecayAlt_P_DifferentialOperatorClasses_inCC_mono
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_9f.hex_bf.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_fold_lin
import Theorems.hex_f9.hex_da.Thm_Formalism_FourierDecayAlt_P_JCTx6_Link2_ckOn_cutF
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_5d.hex_3f.Thm_Formalism_FourierDecayAlt_P_NFRO_good_mono
import Theorems.hex_d1.hex_f7.Thm_Formalism_FourierDecayAlt_P_PBE_cutF_inCC
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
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
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution : NFPairMidAll := by
  intro Cb
  refine ⟨100, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P p f A₀ p₀ χ Y N hH χ' hχ' w hw hN ε hε
  obtain ⟨hχ, -, hf, hfA, hA5, -⟩ := hH
  have hχc := hχ
  have hχ'c := hχ'
  set Bs := p.T.base with hBs
  set s : ℂ := M.sgn P p.l0 with hsdef
  have hs : conj s = s := by rw [hsdef]; unfold M.sgn; simp
  have hid : B.CkOn ⊤ (B.GV P.k P.r) (fun _ : B.Mat P.k P.r => ContinuousLinearMap.id ℂ Wq) := fun g₀ _ =>
    ⟨Set.univ, fun _ => ContinuousLinearMap.id ℂ Wq, isOpen_univ, trivial, contDiffOn_const, fun _ _ _ => rfl⟩
  set F' := TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀ with hF'
  have hF's : B.CkOn ⊤ (B.GV P.k P.r) F' := ckOn_fpm p p₀ hf hid
  have hF'A := inCC_fpm_id p p₀ hfA
  set nn : ℕ := w.length * (2 * P.r + P.k + 1) + (2 * P.r + P.k + 1 + 5) with hnn
  have hbound := CutMP.ER.bound_aux P.r P.k w.length N (A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ)) hN hA5
  obtain ⟨-, ⟨δ₁, hδ₁, hz₁⟩, -⟩ := hχ'
  obtain ⟨-, ⟨δ₂, hδ₂, hz₂⟩, -⟩ := hχ
  set c₀ : ℝ := min δ₁ δ₂ * ε with hc₀
  have hc₀p : 0 < c₀ := mul_pos (lt_min hδ₁ hδ₂) hε
  have hgood : ∀ ψ : ℝ → ℝ, C6.IsCut0 ψ → (∀ x, x < min δ₁ δ₂ → ψ x = 0) →
      CutMP.ER.Good Bs (B.AB P.k P.r) nn c₀ (D.cutF Bs ψ F' ε) := by
    intro ψ hψ hz
    refine ⟨Formalism.FourierDecayAlt.P.JCTx6.Link2.ckOn_cutF Bs hψ hF's ε,
      Formalism.FourierDecayAlt.P.PBE.cutF_inCC Bs hψ hF'A hε _ _ hbound, fun g _ hg => ?_⟩
    by_contra hlt
    push Not at hlt
    apply hg
    have h0 : ψ (Gf P.k P.r Bs.z Bs.z' g / ε) = 0 := hz _ (by rw [div_lt_iff₀ hε]; exact hlt)
    simp only [D.cutF, h0, Complex.ofReal_zero, zero_smul]
  have gu := hgood χ' hχ'c (fun x hx => hz₁ x (lt_of_lt_of_le hx (min_le_left _ _)))
  have gv := hgood χ hχc (fun x hx => hz₂ x (lt_of_lt_of_le hx (min_le_right _ _)))
  have gm := hgood (midCut χ' χ) (isCut0_midCut hχ'c hχc) (fun x hx => by
    simp only [midCut, hz₁ x (lt_of_lt_of_le hx (min_le_left _ _)), hz₂ x (lt_of_lt_of_le hx (min_le_right _ _))]
    norm_num)
  set u := D.cutF Bs χ' F' ε with hu
  set v := D.cutF Bs χ F' ε with hv
  set m := D.cutF Bs (midCut χ' χ) F' ε with hm
  have hm_eq : m = fun g => (1 / 2 : ℂ) • u g + (1 / 2 : ℂ) • v g := by
    funext g
    simp only [hm, hu, hv, D.cutF, midCut]
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  have pe : ∀ X Z : B.Mat P.k P.r → (Wq →L[ℂ] Wp),
      pair0 p X Z w = B.beta Bs (w.foldr (CutMP.ER.opL P.k P.r s) X) Z := fun _ _ => rfl
  set fu := w.foldr (CutMP.ER.opL P.k P.r s) u with hfu
  set fv := w.foldr (CutMP.ER.opL P.k P.r s) v with hfv
  have n5 : 5 ≤ nn := le_trans (by omega : 5 ≤ 2 * P.r + P.k + 1 + 5) (Nat.le_add_left _ _)
  have gfold : ∀ H, CutMP.ER.Good Bs (B.AB P.k P.r) nn c₀ H →
      B.InCC (B.AB P.k P.r) 5 (w.foldr (CutMP.ER.opL P.k P.r s) H) := by
    intro H hG
    have h := CutMP.ER.fold_good CutMP.ER.coefficient_vector_smoothness CutMP.ER.coefficient_vector_in_class CutMP.ER.coefficient_vector_support s w
      (2 * P.r + P.k + 1 + 5) H (CutMP.ER.good_mono (le_of_eq (Nat.add_comm _ _)) hG)
    exact CutMP.ER.inCC_mono (by omega) h.2.1
  have iu := CutMP.ER.inCC_mono n5 gu.2.1
  have iv := CutMP.ER.inCC_mono n5 gv.2.1
  have im := CutMP.ER.inCC_mono n5 gm.2.1
  have ifu := gfold u gu
  have ifv := gfold v gv
  have hAB : B.AB P.k P.r ≤ B.AB P.k P.r := le_rfl

  have hfm : ∀ g ∈ B.GV P.k P.r, w.foldr (CutMP.ER.opL P.k P.r s) m g =
      (1 / 2 : ℂ) • fu g + (1 / 2 : ℂ) • fv g := by
    rw [hm_eq]
    exact fold_lin Bs s _ _ w u v gu.1 gv.1
  have Pmm : pair0 p m m w = (1 / 2 : ℂ) * ((1 / 2 : ℂ) * B.beta Bs fu u + (1 / 2 : ℂ) * B.beta Bs fu v) +
      (1 / 2 : ℂ) * ((1 / 2 : ℂ) * B.beta Bs fv u + (1 / 2 : ℂ) * B.beta Bs fv v) := by
    have hc : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    rw [pe, CutMP.ER.beta_form_congr_holds P.k P.r Wp Wq Bs _ (fun g => (1 / 2 : ℂ) • fu g + (1 / 2 : ℂ) • fv g) m m hfm
      (fun _ _ => rfl), beta_form_linear_left Bs hAB _ _ ifu ifv im, hm_eq, beta_form_conj_linear_right Bs hAB _ _ iu iv ifu,
      beta_form_conj_linear_right Bs hAB _ _ iu iv ifv, hc]

  have capA : CutMP.ER.CapAdj :=
    CutMP.ER.capAdj_of_int (CutMP.ER.capAdjInt_of_scalar CutMP.ER.capacity_adjoint_scalar)
  have hvu : B.beta Bs fv u = (starRingEnd ℂ) (B.beta Bs fu v) := by
    have h1 := CutMP.ER.fold_adj capA CutMP.ER.capacity_theta_facts CutMP.ER.beta_form_congr_holds CutMP.ER.coefficient_vector_smoothness
      CutMP.ER.coefficient_vector_in_class CutMP.ER.coefficient_vector_support Bs hAB hc₀p hs w v u gv gu
    have h2 := CutMP.ER.beta_form_congr_holds P.k P.r Wp Wq Bs v v (w.reverse.foldr (CutMP.ER.opL P.k P.r s) u) fu
      (fun _ _ => rfl) (CutMP.ER.fold_rev CutMP.ER.coefficient_vector_smoothness CutMP.ER.coefficient_vector_congr CutMP.ER.coefficient_vector_commutation s w u gu.1)
    rw [h1, h2, CutMP.ER.beta_conj Bs v fu]
  rw [Pmm, pe u u, pe v v, pe u v, hvu]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re]
  ring
end Formalism.FourierDecayAlt.P.CutBP
