-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.family_expansion_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:28:10.78415+00:00
-- url     : https://prove2.me/submissions/34228dc2-c3ce-4f71-b15a-6e827f0db7f8

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Theorems.hex_5b.hex_c8.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_add_le
import Theorems.hex_13.hex_27.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_Ninf_add
import Theorems.hex_c6.hex_42.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_zero
import Theorems.hex_58.hex_f7.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_Ninf_zero
import Theorems.hex_71.hex_ae.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_eI_eq_card
import Theorems.hex_66.hex_b9.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_Ninf_eI
import Theorems.hex_f5.hex_19.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_aF_sum
import Theorems.hex_5b.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_mem_supp_aF
import Theorems.hex_f3.hex_94.Thm_Formalism_FourierDecayAlt_P_CutBP_V_csmul
import Theorems.hex_00.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_sq_unit_normalization
import Theorems.hex_d7.hex_37.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_sq_unit_normalization_le
import Theorems.hex_4b.hex_97.Thm_Formalism_FourierDecayAlt_P_CutBP_meas_unitF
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
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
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
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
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
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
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
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b C₃ : ℝ) (a₁ : ℕ)
    (d : PieriExpansionData P Wp Wq) (hf : f = unitF p (d.J d.lam)) (hH : 0 ≤ d.H) (hc0 : P.r + 1 ≤ d.c0)
    (hrange : (P.r + 1) * a₁ + d.c0 ≤ d.q0)
    (hGb : (2 * (d.n : ℝ) ^ (3 / 2 : ℝ) * d.H) ^ (P.r + 1) ≤ b ^ (C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2))
    (hP : PieriExpansion p d) (hT : PieriCoefficientBound d) (hD : PieriDegreeConditions p d) (hM : PieriMeasurability p d) : FamilyDerivativeExpansion p f b C₃ a₁ := by
  classical
  have hn0 : (0 : ℝ) ≤ (d.n : ℝ) := Nat.cast_nonneg _
  have hGam0 : 0 ≤ 2 * (d.n : ℝ) ^ (3 / 2 : ℝ) * d.H :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hn0 _)) hH
  have hV0 : ∀ (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (c : Fin (P.r + 1) → ℂ),
      ¬ (D.IsLocPt (TBB.bigPt P.r c) (P.r + 1) ∧ 0 < TBB.Gp p (TBB.bigPt P.r c)) →
      p.V F (TBB.bigPt P.r c) = 0 := by
    intro F c hc
    unfold KB.Pl.V D.vecV
    split_ifs with h1 <;> first | rfl | exact absurd h1 hc
  have hfamV : ∀ ν (c : Fin (P.r + 1) → ℂ), p.V (pieriExpansionUnitFamily p d ν) (TBB.bigPt P.r c) =
      ((scF p (d.J ν) : ℝ) : ℂ) • p.V (d.J ν) (TBB.bigPt P.r c) := fun ν c => V_csmul p (d.J ν) _ _
  have hJV : ∀ ν (c : Fin (P.r + 1) → ℂ), LatticeNorms.N1 (ν - d.lam) ≤ d.q0 →
      D.IsLocPt (TBB.bigPt P.r c) (P.r + 1) → 0 < TBB.Gp p (TBB.bigPt P.r c) →
      p.V (d.J ν) (TBB.bigPt P.r c) =
        ((Real.sqrt (TBB.jN2 p (d.J ν)).toReal : ℝ) : ℂ) • p.V (pieriExpansionUnitFamily p d ν) (TBB.bigPt P.r c) := by
    intro ν c hν hl hg
    rw [hfamV, smul_smul, ← Complex.ofReal_mul]
    by_cases h0 : TBB.jN2 p (d.J ν) = 0
    · rw [(hD.2.1 ν hν).2 h0 c hl hg, smul_zero]
    · have ht := (hD.2.1 ν hν).1
      have hpos : 0 < Real.sqrt (TBB.jN2 p (d.J ν)).toReal :=
        Real.sqrt_pos.mpr (ENNReal.toReal_pos h0 ht.ne)
      rw [scF, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  refine ⟨Fin d.n → ℤ, inferInstance, pieriExpansionUnitFamily p d, d.lam, LatticeNorms.N1, LatticeNorms.Ninf, d.c0, d.q0,
    2 * (d.n : ℝ) ^ (3 / 2 : ℝ) * d.H, ?_, hGam0, LatticeNorms.n1_add_le, LatticeNorms.Ninf_add, LatticeNorms.n1_zero, LatticeNorms.Ninf_zero, ?_,
    hrange, hGb, ?_, fun μ => meas_unitF p _ (hM μ)⟩
  · rw [hf]; rfl
  rotate_left
  · intro μ
    have hl : LatticeNorms.N1 (d.lam - d.lam) ≤ d.q0 := by rw [sub_self, LatticeNorms.n1_zero]; exact Nat.zero_le _
    rw [hf, norm_sq_unit_normalization p _ hD.1 (hD.2.1 d.lam hl).1]
    exact norm_sq_unit_normalization_le p _
  intro μ hμ
  set S := powersetCard (P.r + 1) (univ : Finset (Fin d.n)) with hS
  have hrngI : ∀ I ∈ S, LatticeNorms.N1 (μ + LatticeNorms.eI I - d.lam) ≤ d.q0 := by
    intro I hI
    have hc := (Finset.mem_powersetCard.mp hI).2
    calc LatticeNorms.N1 (μ + LatticeNorms.eI I - d.lam) = LatticeNorms.N1 ((μ - d.lam) + LatticeNorms.eI I) := by congr 1; abel
      _ ≤ LatticeNorms.N1 (μ - d.lam) + LatticeNorms.N1 (LatticeNorms.eI I) := LatticeNorms.n1_add_le _ _
      _ ≤ d.q0 := by rw [LatticeNorms.n1_eI_eq_card, hc]; omega
  let co : Finset (Fin d.n) → ℂ := fun I =>
    ((scF p (d.J μ) : ℝ) : ℂ) * d.tau μ I * ((Real.sqrt (TBB.jN2 p (d.J (μ + LatticeNorms.eI I))).toReal : ℝ) : ℂ)
  refine ⟨LatticeNorms.aF S co, ?_, ?_, ?_⟩
  · funext c
    rw [LatticeNorms.aF_sum S co (fun ν z => z • fun c => p.V (pieriExpansionUnitFamily p d (μ + ν)) (TBB.bigPt P.r c))
      (fun ν => zero_smul _ _), Finset.sum_apply]
    simp only [Pi.smul_apply]
    by_cases hg : D.IsLocPt (TBB.bigPt P.r c) (P.r + 1) ∧ 0 < TBB.Gp p (TBB.bigPt P.r c)
    · obtain ⟨hl, hG⟩ := hg
      rw [hfamV, smul_comm, hP μ hμ c hl hG, Finset.smul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [hJV _ c (hrngI I hI) hl hG, smul_smul, smul_smul]
    · rw [hV0 _ c hg, smul_zero]
      exact (Finset.sum_eq_zero fun I _ => by rw [hV0 _ c hg, smul_zero]).symm
  rotate_left
  · intro ν hν
    obtain ⟨I, hI, rfl⟩ := LatticeNorms.mem_supp_aF S co ν hν
    exact ⟨by rw [LatticeNorms.n1_eI_eq_card, (Finset.mem_powersetCard.mp hI).2], LatticeNorms.Ninf_eI I⟩
  rw [LatticeNorms.aF_sum S co (fun _ z => ‖z‖) (fun _ => norm_zero)]
  have hE0 : 0 ≤ (Real.exp 1 * d.n) ^ (P.r + 1) := pow_nonneg (mul_nonneg (Real.exp_pos 1).le hn0) _
  have hco : ∀ I ∈ S, ‖co I‖ ≤ d.H ^ (P.r + 1) * Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1)) := by
    intro I hI
    have hbd : 0 ≤ d.H ^ (P.r + 1) * Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1)) :=
      mul_nonneg (pow_nonneg hH _) (Real.sqrt_nonneg _)
    have hτ := hT μ hμ I hI
    by_cases h0 : TBB.jN2 p (d.J μ) = 0
    · have hz : scF p (d.J μ) = 0 := by simp [scF, h0]
      simp only [co, hz, Complex.ofReal_zero, zero_mul, norm_zero]
      exact hbd
    · have hμ' : LatticeNorms.N1 (μ - d.lam) ≤ d.q0 := by omega
      have ht := (hD.2.1 μ hμ').1
      have htpos : 0 < (TBB.jN2 p (d.J μ)).toReal := ENNReal.toReal_pos h0 ht.ne
      have hsμ : 0 < Real.sqrt (TBB.jN2 p (d.J μ)).toReal := Real.sqrt_pos.mpr htpos
      have hdeg := hD.2.2 μ hμ h0 I hI
      have hfin : ENNReal.ofReal ((Real.exp 1 * d.n) ^ (P.r + 1)) * TBB.jN2 p (d.J μ) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.ne
      have htI : (TBB.jN2 p (d.J (μ + LatticeNorms.eI I))).toReal ≤
          (Real.exp 1 * d.n) ^ (P.r + 1) * (TBB.jN2 p (d.J μ)).toReal := by
        have h1 := ENNReal.toReal_mono hfin hdeg
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hE0] at h1
      have hsI : Real.sqrt (TBB.jN2 p (d.J (μ + LatticeNorms.eI I))).toReal ≤
          Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1)) * Real.sqrt (TBB.jN2 p (d.J μ)).toReal := by
        rw [← Real.sqrt_mul hE0]
        exact Real.sqrt_le_sqrt htI
      have hnorm : ‖co I‖ = ‖d.tau μ I‖ * ((Real.sqrt (TBB.jN2 p (d.J μ)).toReal)⁻¹ *
          Real.sqrt (TBB.jN2 p (d.J (μ + LatticeNorms.eI I))).toReal) := by
        simp only [co, scF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (TBB.jN2 p (d.J μ)).toReal)),
          abs_of_nonneg (Real.sqrt_nonneg (TBB.jN2 p (d.J (μ + LatticeNorms.eI I))).toReal)]
        ring
      rw [hnorm]
      have hratio : (Real.sqrt (TBB.jN2 p (d.J μ)).toReal)⁻¹ *
          Real.sqrt (TBB.jN2 p (d.J (μ + LatticeNorms.eI I))).toReal ≤ Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1)) := by
        calc _ ≤ (Real.sqrt (TBB.jN2 p (d.J μ)).toReal)⁻¹ * (Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1)) *
              Real.sqrt (TBB.jN2 p (d.J μ)).toReal) := mul_le_mul_of_nonneg_left hsI (inv_nonneg.mpr hsμ.le)
          _ = Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1)) := by
            rw [mul_comm (Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1))), inv_mul_cancel_left₀ hsμ.ne']
      exact mul_le_mul hτ hratio (mul_nonneg (inv_nonneg.mpr hsμ.le) (Real.sqrt_nonneg _)) (pow_nonneg hH _)
  have hsq : Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1)) =
      (Real.sqrt (Real.exp 1) * Real.sqrt d.n) ^ (P.r + 1) := by
    rw [← Real.sqrt_mul (Real.exp_pos 1).le, ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (Real.exp 1 * d.n)) (P.r + 1))]
    congr 1
    rw [← pow_mul, mul_comm (P.r + 1) 2, pow_mul, Real.sq_sqrt (mul_nonneg (Real.exp_pos 1).le hn0)]
  have hn32 : (d.n : ℝ) ^ (3 / 2 : ℝ) = d.n * Real.sqrt d.n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hn0 (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hse : Real.sqrt (Real.exp 1) ≤ 2 := by
    have h4 : Real.exp 1 ≤ 2 ^ 2 := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    calc Real.sqrt (Real.exp 1) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt h4
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hcard : ((S.card : ℕ) : ℝ) ≤ (d.n : ℝ) ^ (P.r + 1) := by
    rw [hS, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (Nat.choose_le_descFactorial _ _).trans (Nat.descFactorial_le_pow _ _)
  have hbase : 0 ≤ (d.n : ℝ) * d.H * (Real.sqrt (Real.exp 1) * Real.sqrt d.n) :=
    mul_nonneg (mul_nonneg hn0 hH) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hb2 : (d.n : ℝ) * d.H * (Real.sqrt (Real.exp 1) * Real.sqrt d.n) ≤ 2 * (d.n * Real.sqrt d.n) * d.H := by
    have h1 := mul_le_mul_of_nonneg_left hse (mul_nonneg (mul_nonneg hn0 hH) (Real.sqrt_nonneg (d.n : ℝ)))
    nlinarith [h1]
  calc ∑ I ∈ S, ‖co I‖ ≤ ∑ I ∈ S, d.H ^ (P.r + 1) * Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1)) :=
        Finset.sum_le_sum hco
    _ = (S.card : ℝ) * (d.H ^ (P.r + 1) * Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d.n : ℝ) ^ (P.r + 1) * (d.H ^ (P.r + 1) * Real.sqrt ((Real.exp 1 * d.n) ^ (P.r + 1))) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg hH _) (Real.sqrt_nonneg _))
    _ = ((d.n : ℝ) * d.H * (Real.sqrt (Real.exp 1) * Real.sqrt d.n)) ^ (P.r + 1) := by rw [hsq]; ring
    _ ≤ (2 * (d.n * Real.sqrt d.n) * d.H) ^ (P.r + 1) := by
        first
          | exact pow_le_pow_left₀ hbase hb2 _
          | exact pow_le_pow_left hbase hb2 _
    _ = (2 * (d.n : ℝ) ^ (3 / 2 : ℝ) * d.H) ^ (P.r + 1) := by rw [hn32]
end Formalism.FourierDecayAlt.P.CutBP
