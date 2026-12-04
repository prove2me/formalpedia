-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.GT.top_level_germ_leading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:08.009219+00:00
-- url     : https://prove2.me/submissions/a41eed86-56a4-41c8-86ac-a34731bf0d65

import Definitions.hex_74.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTop
import Definitions.hex_3d.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCore
import Definitions.hex_0c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopB
import Theorems.hex_93.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_norm_l1T
import Theorems.hex_7b.hex_65.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_base_ne_zero
import Theorems.hex_03.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_root_ne_zero
import Theorems.hex_4c.hex_71.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_root_pow_eq
import Theorems.hex_09.hex_25.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_psi_l
import Theorems.hex_f5.hex_eb.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_const_match1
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
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_67.hex_5d.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_germ_core
import Theorems.hex_34.hex_33.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_ptG_Px
import Theorems.hex_3b.hex_a3.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_qU_pos
import Theorems.hex_57.hex_61.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_rho_bound
import Theorems.hex_84.hex_c7.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_vec_om
import Theorems.hex_3e.hex_fc.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_wPt_Px
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_e8.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBL_wPt_big
import Theorems.hex_05.hex_3f.Thm_Formalism_FourierDecayAlt_P_PBO_vecV_zero_small
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_04.hex_c1.Thm_Formalism_FourierDecayAlt_P_phi_zero_hermitian_curvature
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
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_53.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc2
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.GermRateSplit Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP.GT
theorem _root_.solution : TopCore1 := by
  intro Wp Wq _ _ _ _ _ _ P p F' hF' N b s hb hs hbs h hh K hK hK0
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
  have hszH : D.ptSize h = b - 1 := hh.2
  have hk : 1 ≤ P.k := by have := p.hl.2.2; omega
  have hTT : 0 < TBB.TTp p := mul_pos p.T.base.T_pos p.T.base.T'_pos
  obtain ⟨ε0, hε0, hεG⟩ := hF'.2.2
  have hsmall : ∀ q : C.LPt, p.V F' q ≠ 0 → ε0 ≤ D.ptG (TBB.TTp p) P.r q := by
    intro q hq
    by_contra hlt
    exact hq (PBO.vecV_zero_small p.T.base p.ν' p.m₀ hεG q (not_le.1 hlt))
  obtain ⟨Φ0, hΦs, hΦc, hΦd, hΦV⟩ := phi_zero_hermitian_curvature Wp Wq P p F' hF'
  obtain ⟨σh, dh, Ψ0, hdh, hΨ0, hblk, hlng⟩ :=
    vec_om (p.V F') Φ0 ⟨hΦs, hΦc, hΦd⟩ (fun a σ d ha hm => hΦV a σ d ha hm) h hh.1 m (by omega)
  have hlng' : ∀ z : ℂ, z ≠ 0 → p.V F' (h ++ [(m + 2, z)]) =
      (((qU ^ Fintype.card (G.UT (m + 1 + 1)))⁻¹ : ℝ) : ℂ) • G.OmLong U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (z) := hlng
  have hqE : ∀ n : ℕ, (((qU ^ n)⁻¹ : ℝ) : ℂ) ≠ 0 := fun n => by
    exact_mod_cast (inv_pos.2 (pow_pos qU_pos n)).ne'
  obtain ⟨Kh, hc1, hc2⟩ := const_match1 P.k P.r (TBB.TTp p) b (m + 2) hb hs hbs hk h hszH
  rw [show m + 2 - 1 = m + 1 by omega] at hc1 hc2
  set K' : Set ℂ := (fun d => d / l1T m ^ (m + 1)) '' K with hK'def
  have hK' : IsCompact K' := hK.image (continuous_id.div_const _)
  have hK'0 : (0 : ℂ) ∉ K' := by
    rintro ⟨d, hd, hd0⟩
    have : d = 0 := by simpa [top_base_ne_zero m] using hd0
    exact hK0 (this ▸ hd)
  obtain ⟨MK, hMK⟩ := hK'.isBounded.exists_norm_le
  obtain ⟨mK, hmK, hball⟩ := Metric.isOpen_iff.1 hK'.isClosed.isOpen_compl 0 hK'0
  have hmKle : ∀ y ∈ K', mK ≤ ‖y‖ := by
    intro y hy
    by_contra hlt
    exact hball (by simpa [Metric.mem_ball, dist_zero_right] using not_le.1 hlt) hy
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℂ → ℂ → ℝ, ∀ x y : ℂ, ρ x y =
      √((Complex.normSq (x ^ (m + 1) * y) - TBB.TTp p) ^ (P.k - 1)) / ‖x ^ (m + 1) * y‖ ^ (P.k - 1) *
        √((Complex.normSq (x ^ (m + 1) * y) / (Complex.normSq (x ^ (m + 1) * y) - TBB.TTp p)) ^ N) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨C0, hC0⟩ := germ_core m (D.ptSize h) σh dh hdh Ψ0 hΨ0 (l1T m) (l2T m) (top_base_ne_zero m) (top_root_pow_eq m) 2
    (psi_l m) K' hK' hK'0 ρ (√(((ε0 / (max (Complex.normSq (D.ptMatN h (D.ptSize h)).det) 1 * ‖l1T m‖ ^ (2 * (m + 1)) * (max MK 1) ^ 2))⁻¹) ^ N))
    ((((P.k - 1 : ℕ) : ℝ) + N * ((ε0 / (max (Complex.normSq (D.ptMatN h (D.ptSize h)).det) 1 * ‖l1T m‖ ^ (2 * (m + 1)) * (max MK 1) ^ 2))⁻¹) ^ N) * (TBB.TTp p / mK ^ 2)) (by
      intro x' y hx' hy hne
      have hy0 : y ≠ 0 := fun h0 => hK'0 (h0 ▸ hy)
      have ht0 : l1T m * x'⁻¹ ≠ 0 := mul_ne_zero (top_base_ne_zero m) (inv_ne_zero hx')
      have hc0 : x' ^ (m + 1) * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hx') hy0
      have hV : p.V F' (h ++ [(m + 1, l1T m * x'⁻¹), (1, x' ^ (m + 1) * y)]) ≠ 0 := by
        rw [hblk _ _ ht0 hc0]
        exact smul_ne_zero (hqE _) hne
      have hG := hsmall _ hV
      rw [ptG_Px (TBB.TTp p) h (m + 1) (by omega) P.r (by omega)] at hG
      have hnc : Complex.normSq (x' ^ (m + 1) * y) = ‖x'‖ ^ (2 * (m + 1)) * ‖y‖ ^ 2 := by
        rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_pow]
        ring
      rw [hρdef]
      exact rho_bound (TBB.TTp p) ε0 (Complex.normSq (D.ptMatN h (D.ptSize h)).det) MK mK hTT hε0
        (Complex.normSq_nonneg _) hmK (P.k - 1) N m (l1T m) x' y (x' ^ (m + 1) * y) (top_base_ne_zero m) hx' hy0 hc0
        (hMK y hy) (hmKle y hy) hnc hG)
  obtain ⟨MD, hMD⟩ := hK.isBounded.exists_norm_le
  refine ⟨|Kh| * (max MD 1) ^ (P.k - 1) * C0, fun x hx d hd => ?_⟩
  have hd0 : d ≠ 0 := fun h0 => hK0 (h0 ▸ hd)
  have hx1 : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hcne : x ^ (m + 1) * d ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) hd0
  have ht : l1T m * (l1T m * x)⁻¹ = x⁻¹ := by field_simp [top_base_ne_zero m]
  have hcx : (l1T m * x) ^ (m + 1) * (d / l1T m ^ (m + 1)) = x ^ (m + 1) * d := by
    field_simp [top_base_ne_zero m]
    ring
  have hnx : ‖l1T m * x‖ = ‖x‖ := by rw [norm_mul, norm_l1T, one_mul]
  have hgerm := hC0 (l1T m * x) (mul_ne_zero (top_base_ne_zero m) hx) (d / l1T m ^ (m + 1)) ⟨d, hd, rfl⟩
  rw [ht, hcx, hnx] at hgerm
  have hT0 : (coT (m + 2) x none * (omT p N (ptT (m + 2) h x d none) : ℂ)) • p.V F' (ptT (m + 2) h x d none) =
      ((Kh * ‖d‖ ^ (P.k - 1) : ℝ) : ℂ) • (((‖x⁻¹‖ ^ ((m + 1) ^ 2) * ρ (l1T m * x) (d / l1T m ^ (m + 1)) : ℝ) : ℂ) •
        G.OmBlock U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (x⁻¹) (x ^ (m + 1) * d)) := by
    show (((‖x‖ ^ (m + 1) : ℝ) : ℂ) * (omT p N (h ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * d)]) : ℂ)) •
        p.V F' (h ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * d)]) = _
    by_cases hB : G.OmBlock U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (x⁻¹) (x ^ (m + 1) * d) = 0
    · rw [hblk _ _ hx1 hcne, hB]
      simp
    have hV : p.V F' (h ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * d)]) ≠ 0 := by
      rw [hblk _ _ hx1 hcne]
      exact smul_ne_zero (hqE _) hB
    have hG := hsmall _ hV
    have hw := wPt_Px (TBB.TTp p) h (m + 1) (by omega) P.r (by omega) x⁻¹ (x ^ (m + 1) * d)
      (lt_of_lt_of_le hε0 hG).ne'
    have e1 := hc1 x d hx hd0
    have hreal : ‖x‖ ^ (m + 1) * (√(TBB.nPt P.k P.r (TBB.TTp p) (h ++ [(m + 1, x⁻¹), (1, x ^ (m + 1) * d)])) *
          √((Complex.normSq (x ^ (m + 1) * d) / (Complex.normSq (x ^ (m + 1) * d) - TBB.TTp p)) ^ N)) *
          (qU ^ ((m + 1) + (Fintype.card (G.UT (m + 1)) + (m + 1))))⁻¹ =
        Kh * ‖d‖ ^ (P.k - 1) * (‖x⁻¹‖ ^ ((m + 1) ^ 2) *
          (√((Complex.normSq (x ^ (m + 1) * d) - TBB.TTp p) ^ (P.k - 1)) / ‖x ^ (m + 1) * d‖ ^ (P.k - 1) *
            √((Complex.normSq (x ^ (m + 1) * d) / (Complex.normSq (x ^ (m + 1) * d) - TBB.TTp p)) ^ N))) := by
      linear_combination √((Complex.normSq (x ^ (m + 1) * d) / (Complex.normSq (x ^ (m + 1) * d) - TBB.TTp p)) ^ N) * e1
    rw [hblk _ _ hx1 hcne, smul_smul, smul_smul, hρdef, hcx]
    congr 1
    simp only [omT, hw]
    exact_mod_cast hreal
  have hroots : G.rootSet (m + 2) (epsT (m + 2) * d) = (G.rootSet (m + 2) (d / l1T m ^ (m + 1))).image (fun z => l2T m * z) := by
    ext z
    simp only [G.rootSet, Multiset.mem_toFinset, Polynomial.mem_nthRoots (show 0 < m + 2 by omega),
      Finset.mem_image]
    have hm1 : ((-1 : ℂ)) ^ (m + 3) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    constructor
    · intro hz
      refine ⟨z / l2T m, ?_, by field_simp [top_root_ne_zero m]⟩
      rw [div_pow, hz, top_root_pow_eq, epsT]
      field_simp [top_base_ne_zero m]
      try ring
    · rintro ⟨w, hw, rfl⟩
      rw [mul_pow, top_root_pow_eq, hw, epsT]
      field_simp [top_base_ne_zero m]
      try ring
  have hsum : ∑ z ∈ G.rootSet (m + 2) (d / l1T m ^ (m + 1)), (coT (m + 2) x (some (l2T m * z)) *
        (omT p N (ptT (m + 2) h x d (some (l2T m * z))) : ℂ)) • p.V F' (ptT (m + 2) h x d (some (l2T m * z))) =
      -(((Kh * ‖d‖ ^ (P.k - 1) : ℝ) : ℂ) • (((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) (d / l1T m ^ (m + 1)),
        (((‖l2T m * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * conj (G.psi ((2 : ℝ) : ℂ) (((m : ℂ) + 2) * z * (l1T m * x)))) •
          G.OmLong U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (l2T m * z))) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : z ^ (m + 2) = d / l1T m ^ (m + 1) :=
      (Polynomial.mem_nthRoots (show 0 < m + 2 by omega)).1 (Multiset.mem_toFinset.1 hz)
    have hd' : d / l1T m ^ (m + 1) ≠ 0 := div_ne_zero hd0 (pow_ne_zero _ (top_base_ne_zero m))
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz'
      exact hd' hz'.symm
    have hu : l2T m * z ≠ 0 := mul_ne_zero (top_root_ne_zero m) hz0
    have hud : ‖(l2T m * z) ^ (m + 2)‖ = ‖d‖ := by
      rw [mul_pow, top_root_pow_eq, hz']
      simp [norm_l1T]
    show (-(G.psi U.betaU (((m + 2 : ℕ) : ℂ) * (l2T m * z) * x) *
        ((Real.pi ^ (m + 1) * (((m + 2 : ℕ) : ℝ) * ‖l2T m * z‖ ^ (m + 1))⁻¹ : ℝ) : ℂ)) *
        (omT p N (h ++ [(m + 2, l2T m * z)]) : ℂ)) • p.V F' (h ++ [(m + 2, l2T m * z)]) = _
    by_cases hL : G.OmLong U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (l2T m * z) = 0
    · rw [hlng' _ hu, hL]
      simp
    have hV : p.V F' (h ++ [(m + 2, l2T m * z)]) ≠ 0 := by
      rw [hlng' _ hu]
      exact smul_ne_zero (hqE _) hL
    have hG := hsmall _ hV
    have hw := PBL.wPt_big (TBB.TTp p) h (m + 2) (l2T m * z) P.r (by omega) (by omega)
      (lt_of_lt_of_le hε0 hG)
    have hpsi : G.psi U.betaU (((m + 2 : ℕ) : ℂ) * (l2T m * z) * x) =
        conj (G.psi ((2 : ℝ) : ℂ) (((m : ℂ) + 2) * z * (l1T m * x))) := by
      rw [← psi_l m]
      congr 1
      field_simp [top_base_ne_zero m]
      push_cast
      ring
    have e2 := hc2 (l2T m * z) hu
    rw [hud] at e2
    have e2c := congrArg (fun t : ℝ => (t : ℂ)) e2
    rw [hlng' _ hu, smul_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    simp only [omT, hw, one_pow, Real.sqrt_one, mul_one, hpsi]
    push_cast at e2c ⊢
    linear_combination (-conj (G.psi ((2 : ℝ) : ℂ) (((m : ℂ) + 2) * z * (l1T m * x)))) * e2c
  have heq : ∑ j ∈ Finset.insertNone (G.rootSet (m + 2) (epsT (m + 2) * d)),
      (coT (m + 2) x j * (omT p N (ptT (m + 2) h x d j) : ℂ)) • p.V F' (ptT (m + 2) h x d j) =
      ((Kh * ‖d‖ ^ (P.k - 1) : ℝ) : ℂ) • (((‖x⁻¹‖ ^ ((m + 1) ^ 2) * ρ (l1T m * x) (d / l1T m ^ (m + 1)) : ℝ) : ℂ) • G.OmBlock U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (x⁻¹) (x ^ (m + 1) * d) -
          ((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) (d / l1T m ^ (m + 1)),
            (((‖l2T m * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * conj (G.psi ((2 : ℝ) : ℂ) (((m : ℂ) + 2) * z * (l1T m * x)))) •
              G.OmLong U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (l2T m * z)) := by
    rw [Finset.sum_insertNone, hroots,
      Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ (top_root_ne_zero m) hab)]
    beta_reduce
    rw [hT0, hsum, smul_sub, sub_eq_add_neg]
  rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hdle : ‖d‖ ^ (P.k - 1) ≤ (max MD 1) ^ (P.k - 1) :=
    pow_le_pow_left₀ (norm_nonneg _) ((hMD d hd).trans (le_max_left _ _)) _
  have h0 : 0 ≤ C0 * ‖x‖⁻¹ := (norm_nonneg _).trans hgerm
  calc |Kh| * ‖d‖ ^ (P.k - 1) * ‖(((‖x⁻¹‖ ^ ((m + 1) ^ 2) * ρ (l1T m * x) (d / l1T m ^ (m + 1)) : ℝ) : ℂ) • G.OmBlock U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (x⁻¹) (x ^ (m + 1) * d) -
          ((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) (d / l1T m ^ (m + 1)),
            (((‖l2T m * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * conj (G.psi ((2 : ℝ) : ℂ) (((m : ℂ) + 2) * z * (l1T m * x)))) •
              G.OmLong U.betaU (m + 1) (U.PhiTop (p := D.ptSize h) (s := m + 1 + 1) U.betaU σh dh Ψ0) (l2T m * z))‖
      ≤ |Kh| * (max MD 1) ^ (P.k - 1) * (C0 * ‖x‖⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdle (abs_nonneg _)) hgerm (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _))
    _ = |Kh| * (max MD 1) ^ (P.k - 1) * C0 * ‖x‖⁻¹ := by ring
end Formalism.FourierDecayAlt.P.CutBP.GT
