-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.GA.jAGroupAdj_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:51:48.194139+00:00
-- url     : https://prove2.me/submissions/f3e26329-eb4b-4d0b-9a6d-ef2d6f158c68

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_67.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
import Theorems.hex_61.hex_86.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_isCut0_gaChi
import Theorems.hex_ba.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_opApply_zero_fn
import Theorems.hex_c0.hex_97.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_JF_zero_fn
import Theorems.hex_e7.hex_77.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_ckOn_zero_fn
import Theorems.hex_34.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_GA_inCC_zero_fn
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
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
import Theorems.hex_75.hex_4a.Thm_Formalism_FourierDecayAlt_P_JCTx2_JF_cutF
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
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
import Theorems.hex_89.hex_1c.Thm_Formalism_FourierDecayAlt_P_b_any_of_xi
import Theorems.hex_ff.hex_b7.Thm_Formalism_FourierDecayAlt_P_clause_of_regularized_limit
import Theorems.hex_61.hex_ba.Thm_Formalism_FourierDecayAlt_P_compactly_supported_monotone
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_matrix_coefficient_integrable_all
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] NFOne.sg_val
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
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.GA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JA.GA
theorem _root_.solution (hCut : GACutGraded) (hComm : GAJComm) (hPair : GAPair) : JAGroupAdj := by
  obtain ⟨Cg₁, hCg₁, hC1⟩ := hCut
  obtain ⟨Cc, Cg₂, hCc, hCg₂, hC2⟩ := hComm
  refine ⟨Cc, max Cg₁ Cg₂, le_max_of_le_left hCg₁, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ hB v e hFr Θ d Bg hd hBg hΘ hCoef ε hε J₁ J₂ hJ₁ hJ₂ hvan
    hΘJ₁ hΘJ₂
  have hr1 : (0 : ℝ) ≤ (S.G.r : ℝ) + 1 := by positivity
  have hBg1 : Cg₁ * ((S.G.r : ℝ) + 1) ≤ Bg :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr1) hBg
  have hBg2 : Cg₂ * ((S.G.r : ℝ) + 1) ≤ Bg :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr1) hBg
  have hBg0 : 0 ≤ Bg := le_trans (mul_nonneg (le_max_of_le_left hCg₁) hr1) hBg
  have hχ0 : ∀ x, x < 1 / 2 → gaChi x = 0 := fun x hx => by
    show Real.smoothTransition (2 * x - 1) = 0
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ x, 1 ≤ x → gaChi x = 1 := fun x hx => by
    show Real.smoothTransition (2 * x - 1) = 1
    exact Real.smoothTransition.one_of_one_le (by linarith)

  have hrep : ∀ (J : GFn S v) (t : ℝ), 0 < t →
      LocCC S T v (B.AB S.G.k S.G.r + Cc * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 +
          6 * (S.G.r : ℝ) * ((B.opOrder Θ : ℝ) + 5) + d + 2 * Bg * ((B.opOrder Θ : ℝ) + 5)) Bg J →
      ∃ F : GFn S v, B.CkOn ⊤ (B.GV S.G.k S.G.r) F ∧
        CCg S v (B.AB S.G.k S.G.r + Cc * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 +
          6 * (S.G.r : ℝ) * ((B.opOrder Θ : ℝ) + 5) + d + 2 * Bg * ((B.opOrder Θ : ℝ) + 5)) Bg F ∧
        (∀ g ∈ B.GV S.G.k S.G.r, F g ≠ 0 → t / 2 ≤ GfP S T v g) ∧
        (∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT, t ≤ GfP S T v (B.gq (T v).base x) →
          B.JF (T v).base F (B.gq (T v).base x) = J (B.gq (T v).base x)) ∧
        (∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT, J (B.gq (T v).base x) = 0 →
          B.JF (T v).base F (B.gq (T v).base x) = 0) := by
    intro J t ht hJ
    obtain ⟨F₀, hF₀s, hF₀g, hF₀e⟩ := hJ.2 (t / 2) (by positivity)
    obtain ⟨hcs, hcg⟩ := hC1 S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)) (T v).base gaChi isCut0_gaChi t
      (B.AB S.G.k S.G.r + Cc * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 +
          6 * (S.G.r : ℝ) * ((B.opOrder Θ : ℝ) + 5) + d + 2 * Bg * ((B.opOrder Θ : ℝ) + 5)) Bg F₀ ht hBg1 hF₀s hF₀g
    refine ⟨D.cutF (T v).base gaChi F₀ t, hcs, hcg, ?_, ?_, ?_⟩
    · intro g _ hg
      by_contra hlt
      push Not at hlt
      unfold GfP at hlt
      have h0 : gaChi (Formalism.QuantumDeterminants.Gf S.G.k S.G.r (T v).base.z (T v).base.z' g / t) = 0 :=
        hχ0 _ (by rw [div_lt_iff₀ ht]; linarith)
      apply hg
      simp [Formalism.FourierDecayAlt.D.cutF, h0]
    · intro x hx hle
      have hle' := hle
      unfold GfP at hle'
      have h1 : gaChi (Formalism.QuantumDeterminants.Gf S.G.k S.G.r (T v).base.z (T v).base.z' (B.gq (T v).base x) / t) = 1 :=
        hχ1 _ (by rw [le_div_iff₀ ht]; linarith)
      rw [Formalism.FourierDecayAlt.P.JCTx2.JF_cutF, h1, ← hF₀e x hx (by linarith)]
      simp
    · intro x hx h0
      rw [Formalism.FourierDecayAlt.P.JCTx2.JF_cutF]
      by_cases hlt : GfP S T v (B.gq (T v).base x) < t / 2
      · unfold GfP at hlt
        have h0' : gaChi (Formalism.QuantumDeterminants.Gf S.G.k S.G.r (T v).base.z (T v).base.z' (B.gq (T v).base x) / t) = 0 :=
          hχ0 _ (by rw [div_lt_iff₀ ht]; linarith)
        rw [h0']
        simp
      · push Not at hlt
        rw [← hF₀e x hx hlt, h0, smul_zero]

  obtain ⟨-, -, -, -, -, -, hB3P⟩ := Formalism.FourierDecayAlt.P.b_any_of_xi S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))
    (T v).base (B.AB S.G.k S.G.r) le_rfl
  have hAB0 : (0 : ℝ) ≤ B.AB S.G.k S.G.r := by unfold B.AB; positivity
  obtain ⟨-, hSC⟩ := Formalism.FourierDecayAlt.P.clause_of_regularized_limit S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)) (T v).base
    (B.AB S.G.k S.G.r) hAB0
    (Formalism.FourierDecayAlt.P.matrix_coefficient_integrable_all S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)) (T v).base _ le_rfl)
  obtain ⟨F₁, hF₁s, hF₁g, hF₁supp, hF₁e, hF₁z⟩ := hrep J₁ ε hε hJ₁
  obtain ⟨F₂, hF₂s, hF₂g, hF₂supp, hF₂e, -⟩ := hrep J₂ (ε / 2) (by positivity) hJ₂
  have hε' : (0 : ℝ) < ε / 2 / 2 := by positivity
  have hs₁ : ∀ g ∈ B.GV S.G.k S.G.r, F₁ g ≠ 0 →
      ε / 2 / 2 ≤ Formalism.QuantumDeterminants.Gf S.G.k S.G.r (T v).base.z (T v).base.z' g := fun g hg h =>
    le_trans (by linarith) (hF₁supp g hg h)
  have hs₂ : ∀ g ∈ B.GV S.G.k S.G.r, F₂ g ≠ 0 →
      ε / 2 / 2 ≤ Formalism.QuantumDeterminants.Gf S.G.k S.G.r (T v).base.z (T v).base.z' g := fun g hg h => hF₂supp g hg h
  have hd'0 : (0 : ℝ) ≤ d + Bg * ((B.opOrder Θ : ℝ) + 5) := by positivity
  have hPoly : B.PolyCoef (T v).base (ε / 2 / 2) (d + Bg * ((B.opOrder Θ : ℝ) + 5)) (B.opOrder Θ + 5) Θ := by
    intro Tm hTm
    obtain ⟨Cb, hCb⟩ := hCoef Tm hTm (ε / 2 / 2) hε' (B.opOrder Θ + 5)
    refine ⟨Cb, fun u w hu hw hl g hg hG => ?_⟩
    have h := hCb u w hu hw hl g hg hG
    have e : d + Bg * ((B.opOrder Θ + 5 : ℕ) : ℝ) = d + Bg * ((B.opOrder Θ : ℝ) + 5) := by push_cast; ring
    rw [e] at h
    exact h
  have hcc : ∀ F : GFn S v, CCg S v (B.AB S.G.k S.G.r + Cc * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 +
          6 * (S.G.r : ℝ) * ((B.opOrder Θ : ℝ) + 5) + d + 2 * Bg * ((B.opOrder Θ : ℝ) + 5)) Bg F →
      B.InCC (B.AB S.G.k S.G.r + (d + Bg * ((B.opOrder Θ : ℝ) + 5))) (B.opOrder Θ + 5) F := by
    intro F hF
    obtain ⟨c, hc⟩ := hF (B.opOrder Θ + 5)
    refine ⟨c, Formalism.FourierDecayAlt.P.compactly_supported_monotone S.G.k S.G.r _ _ _ c _ F ?_ hc⟩
    have h0 : 0 ≤ Cc * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 := mul_nonneg (mul_nonneg hCc hr1) (sq_nonneg _)
    have h1 : (0 : ℝ) ≤ 6 * (S.G.r : ℝ) * ((B.opOrder Θ : ℝ) + 5) := by positivity
    push_cast
    linarith
  have hβ := hB3P Θ (ε / 2 / 2) (d + Bg * ((B.opOrder Θ : ℝ) + 5)) hε' hd'0 hΘ.1 hΘ.2 hPoly F₁ F₂
    (hcc F₁ hF₁g) (hcc F₂ hF₂g) hs₁ hs₂
  obtain ⟨-, -, hF₁5, hF₂5, hΘF₁5, hΘF₂5, -⟩ := hSC Θ (ε / 2 / 2) (d + Bg * ((B.opOrder Θ : ℝ) + 5)) hε' hd'0
    hΘ.1 hPoly F₁ F₂ (hcc F₁ hF₁g) (hcc F₂ hF₂g) hs₁ hs₂

  have hJF₁ : ∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT,
      J₁ (B.gq (T v).base x) = B.JF (T v).base F₁ (B.gq (T v).base x) := by
    intro x hx
    by_cases hG : GfP S T v (B.gq (T v).base x) < ε
    · rw [hvan x hx hG, hF₁z x hx (hvan x hx hG)]
    · push Not at hG
      exact (hF₁e x hx hG).symm

  have hAJ := hC2 E Wp Wq S T f χ ν' m₀ top A₀ hB v Θ d Bg hd hBg2 hΘ hCoef
  have hi := hAJ (ε / 2) F₁ (by positivity) hF₁s hF₁g hF₁supp Set.univ J₁ isOpen_univ hJ₁.1
    (fun x hx _ => hJF₁ x hx)
  have hii := hAJ 1 0 one_pos ckOn_zero_fn (fun m => inCC_zero_fn _ m) (fun g _ h => absurd rfl h)
    (Set.Iio ε) J₁ isOpen_Iio hJ₁.1 (fun x hx hG => by rw [JF_zero_fn]; exact hvan x hx hG)
  have hiii := hAJ (ε / 2 / 2) F₂ hε' hF₂s hF₂g hF₂supp (Set.Ioi (ε / 2)) J₂ isOpen_Ioi hJ₂.1
    (fun x hx hG => (hF₂e x hx (le_of_lt hG)).symm)

  have hL := hPair Cc E Wp Wq S T f χ ν' m₀ top A₀ hB v e hFr (B.opApply Θ J₁) J₂ (B.opApply Θ F₁) F₂
    hΘJ₁ hJ₂.1 hΘF₁5 hF₂5 (by
      refine Filter.Eventually.of_forall fun x hx => ⟨(hi x hx (Set.mem_univ _)).1, fun hne => ?_⟩
      by_cases hG : GfP S T v (B.gq (T v).base x) < ε
      · exact absurd (by simpa [opApply_zero_fn, JF_zero_fn] using (hii x hx hG).1) hne
      · push Not at hG
        exact (hF₂e x hx (by linarith)).symm)
  have hR := hPair Cc E Wp Wq S T f χ ν' m₀ top A₀ hB v e hFr J₁ (B.opAdj Θ J₂) F₁ (B.opAdj Θ F₂)
    hJ₁.1 hΘJ₂ hF₁5 hΘF₂5 (by
      refine Filter.Eventually.of_forall fun x hx => ⟨hJF₁ x hx, fun hne => ?_⟩
      by_cases hG : GfP S T v (B.gq (T v).base x) < ε
      · exact absurd (hvan x hx hG) hne
      · push Not at hG
        exact (hiii x hx (show GfP S T v (B.gq (T v).base x) ∈ Set.Ioi (ε / 2) by
          simp only [Set.mem_Ioi]; linarith)).2)
  rw [hL, hR]
  exact hβ
end Formalism.FourierDecayAlt.P.CutMP.JA.GA
