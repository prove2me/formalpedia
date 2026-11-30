-- Prove2me | solution 1 for GaussianSobolev.mollify_cutoff_smooth_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:45:10.21281+00:00
-- url     : https://prove2.me/submissions/6f8ddc5f-805f-4290-883f-567c6dba053f

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_5e.hex_49.Thm_GaussianSobolev_mollify_smooth
import Theorems.hex_fc.hex_47.Thm_GaussianSobolev_mollify_compact_support
import Theorems.hex_47.hex_cd.Thm_GaussianSobolev_smoothCutoffR_contDiff
import Theorems.hex_c4.hex_cc.Thm_GaussianSobolev_smoothCutoffR_hasCompactSupport
import Theorems.hex_bf.hex_1c.Thm_GaussianSobolev_smoothCutoffR_le_one
import Theorems.hex_6d.hex_d8.Thm_GaussianSobolev_smoothCutoffR_nonneg
import Theorems.hex_7c.hex_58.Thm_GaussianSobolev_smoothCutoffR_support_subset


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f : E n → ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf_int : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε (f * smoothCutoffR R)) ∧
    HasCompactSupport (mollify ε (f * smoothCutoffR R)) := by
  constructor
  · apply mollify_smooth _ _ hε
    · exact HasCompactSupport.mul_left (smoothCutoffR_hasCompactSupport hR)
    · rw [MeasureTheory.locallyIntegrable_iff]
      intro K hK
      have hf_K : IntegrableOn f K volume := hf_int.integrableOn_isCompact hK
      apply Integrable.mono hf_K
      · exact (hf_int.aestronglyMeasurable.mul
          (smoothCutoffR_contDiff hR).continuous.aestronglyMeasurable).restrict
      · filter_upwards with x
        simp only [Pi.mul_apply, Real.norm_eq_abs]
        calc |f x * smoothCutoffR R x|
            = |f x| * |smoothCutoffR R x| := abs_mul _ _
          _ ≤ |f x| * 1 := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [abs_of_nonneg (smoothCutoffR_nonneg R x)]
              exact smoothCutoffR_le_one R x
          _ = |f x| := mul_one _
  · have h_supp : tsupport (f * smoothCutoffR R) ⊆ Metric.closedBall (0 : E n) (2 * R) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      rw [Function.mem_support, Pi.mul_apply] at hx
      have hχ : smoothCutoffR R x ≠ 0 := fun h => hx (by simp [h])
      exact smoothCutoffR_support_subset hR (Function.mem_support.mpr hχ)
    have h_mollify_supp := mollify_compact_support hR h_supp hε
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (2 * R + ε * Real.sqrt n))
    intro x hx
    exact h_mollify_supp (subset_closure hx)
end GaussianSobolev
