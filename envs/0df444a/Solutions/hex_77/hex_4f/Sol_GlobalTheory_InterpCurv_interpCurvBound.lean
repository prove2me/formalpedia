-- Prove2me | solution 1 for GlobalTheory.InterpCurv.interpCurvBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:06:27.331463+00:00
-- url     : https://prove2.me/submissions/546cd683-727b-4579-b915-dfb7c2b7c947

import Mathlib
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_24.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricCurvatureBoundStatement
import Definitions.hex_df.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBoundStatement
import Definitions.hex_c5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutWeightContDiffOnMemIcc
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedMetricPositiveStatement
import Definitions.hex_bd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationAgreesFarStatement
import Definitions.hex_e4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffInterpolationUniformLimitStatement
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBound
import Theorems.hex_6e.hex_9e.Thm_GlobalTheory_InterpCurv_weightBound_const
import Theorems.hex_31.hex_96.Thm_GlobalTheory_T_cutoff_interpolation_agrees_far
import Theorems.hex_f4.hex_9a.Thm_GlobalTheory_T_cutoff_interpolation_uniform_limit
import Theorems.hex_76.hex_35.Thm_GlobalTheory_T_interpolated_metric_curvature_bound
import Theorems.hex_8a.hex_67.Thm_GlobalTheory_T_interpolated_metric_positive
import Theorems.hex_38.hex_19.Thm_GlobalTheory_T_log_metric_gradient_form_bound
import Theorems.hex_a7.hex_07.Thm_GlobalTheory_cutWeight_contDiffOn_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution : InterpCurvBound := by
  intro Cμ C₀ C₂ C₃ CP κ χ hκ hχ
  obtain ⟨K, hK⟩ := GlobalTheory.T.log_metric_gradient_form_bound Cμ CP κ χ hκ hχ
  refine ⟨2 * (|C₀| + |C₃| + 2 * C₂ ^ 2 + 4 * |K| + 3 * K ^ 2), ?_⟩
  intro ι n _ _ _ U H₀ H r G hD
  have hr1 : ∀ z ∈ U, 1 < r z := fun z hz =>
    (Real.one_lt_exp_iff.2 one_pos).trans_le (hD.exp_le z hz)
  have hW : ∀ s, IsWeight χ κ r s →
      ContDiffOn ℝ ∞ s U ∧ (∀ z ∈ U, s z ∈ Icc (0 : ℝ) 1) ∧ (0 ≤ Cμ → WeightBound K Cμ U r s G) := by
    rintro s (⟨c, hc, rfl⟩ | ⟨t, ht, R, hR, rfl⟩)
    · exact ⟨contDiffOn_const, fun _ _ => hc, fun _ => weightBound_const K Cμ U r G hc⟩
    · obtain ⟨h1, h2⟩ := GlobalTheory.cutWeight_contDiffOn_mem_Icc hχ κ hR hD.smooth_r hD.exp_le
      refine ⟨contDiffOn_const.mul h1, fun z hz => ⟨mul_nonneg ht.1 (h2 z hz).1, ?_⟩,
        fun hC => hK ι U r G hC hD.pos₀.1 hD.smooth_r hD.exp_le hD.posSemidef_G hD.grad_le hD.ddc_log_le
          t ht R hR⟩
      exact mul_le_one₀ ht.2 (h2 z hz).1 (h2 z hz).2
  refine ⟨fun s hs => ?_, fun t ht R hR => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hW s hs
    obtain ⟨b1, b2, b3⟩ := GlobalTheory.T.interpolated_metric_positive hD.pos₀ hD.pos hD.exp_le h1 h2 hD.comparable
    exact ⟨b1, GlobalTheory.T.interpolated_metric_curvature_bound hD.pos₀ hD.pos hr1 h1 hD.posSemidef_G hD.comparable hD.conn_le
      hD.curv_le hD.curv₀_le h3, b2, b3⟩
  · obtain ⟨h1, h2, -⟩ := hW _ (Or.inr ⟨t, ht, R, hR, rfl⟩)
    exact GlobalTheory.T.cutoff_interpolation_agrees_far hχ hR hD.exp_le
      (GlobalTheory.T.interpolated_metric_positive hD.pos₀ hD.pos hD.exp_le h1 h2 hD.comparable).1
  · exact GlobalTheory.T.cutoff_interpolation_uniform_limit hχ hκ hD.pos₀ hD.pos hD.smooth_r hD.exp_le hD.comparable
end GlobalTheory.InterpCurv
