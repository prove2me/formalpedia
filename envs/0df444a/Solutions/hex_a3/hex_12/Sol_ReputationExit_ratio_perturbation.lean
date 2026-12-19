-- Prove2me | solution 1 for ReputationExit.ratio_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:43:04.208898+00:00
-- url     : https://prove2.me/submissions/9dea17c8-b4b4-48fb-bdad-1f36905db142

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

lemma ratio_alg {a W ag Wg M : ℝ} (ha : 0 ≤ a) (haW : a ≤ W) (hag : |ag| ≤ M) (hWg : |Wg| ≤ M)
    (hMW : M < W) :
    |(a + ag) / (W + Wg) - a / W| ≤ 2 * M / (W - M) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hag
  have hW : 0 < W := by linarith
  have hWWg : W - M ≤ W + Wg := by linarith [neg_abs_le Wg]
  have hden : 0 < W + Wg := by linarith
  have hWM : 0 < W - M := by linarith
  rw [div_sub_div _ _ hden.ne' hW.ne', abs_div, abs_of_pos (mul_pos hden hW)]
  rw [div_le_div_iff₀ (mul_pos hden hW) hWM]
  have h1 : |(a + ag) * W - (W + Wg) * a| ≤ 2 * W * M := by
    have e : (a + ag) * W - (W + Wg) * a = W * ag - a * Wg := by ring
    rw [e]
    calc |W * ag - a * Wg| ≤ |W * ag| + |a * Wg| := abs_sub _ _
      _ = W * |ag| + a * |Wg| := by rw [abs_mul, abs_mul, abs_of_pos hW, abs_of_nonneg ha]
      _ ≤ W * M + W * M := by
          gcongr
      _ = 2 * W * M := by ring
  calc |(a + ag) * W - (W + Wg) * a| * (W - M) ≤ 2 * W * M * (W - M) :=
        mul_le_mul_of_nonneg_right h1 hWM.le
    _ ≤ 2 * W * M * (W + Wg) := mul_le_mul_of_nonneg_left hWWg (by positivity)
    _ = 2 * M * ((W + Wg) * W) := by ring

/-- **Perturbation of a normalized weight.** Reweighting a finite positive weight `w` by `1 + g`
moves the normalized mass of every measurable set by at most `2M/(W-M)`, where `W = ∫ w` and
`M = ∫ w|g| < W`. -/
theorem ratio_perturbation_main {μ : Measure ℝ} (w g : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ) (hwg : Integrable (fun x => w x * g x) μ)
    (hMW : ∫ x, w x * |g x| ∂μ < ∫ x, w x ∂μ) :
    |(∫ x in S, w x * (1 + g x) ∂μ) / (∫ x, w x * (1 + g x) ∂μ) -
        (∫ x in S, w x ∂μ) / (∫ x, w x ∂μ)| ≤
      2 * (∫ x, w x * |g x| ∂μ) / ((∫ x, w x ∂μ) - ∫ x, w x * |g x| ∂μ) := by
  have habs : Integrable (fun x => w x * |g x|) μ := by
    have := hwg.norm
    refine this.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
  have e1 : ∀ T : Set ℝ, ∫ x in T, w x * (1 + g x) ∂μ =
      (∫ x in T, w x ∂μ) + ∫ x in T, w x * g x ∂μ := by
    intro T
    rw [← integral_add hwi.integrableOn hwg.integrableOn]
    congr 1; funext x; ring
  have e2 : ∫ x, w x * (1 + g x) ∂μ = (∫ x, w x ∂μ) + ∫ x, w x * g x ∂μ := by
    have := e1 univ; simpa only [Measure.restrict_univ] using this
  rw [e1, e2]
  apply ratio_alg
  · exact setIntegral_nonneg hS (fun x _ => hw x)
  · exact setIntegral_le_integral hwi (Filter.Eventually.of_forall hw)
  · calc |∫ x in S, w x * g x ∂μ| ≤ ∫ x in S, |w x * g x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x in S, w x * |g x| ∂μ := by
          congr 1; funext x; rw [abs_mul, abs_of_nonneg (hw x)]
      _ ≤ ∫ x, w x * |g x| ∂μ := setIntegral_le_integral habs
          (Filter.Eventually.of_forall (fun x => mul_nonneg (hw x) (abs_nonneg _)))
  · calc |∫ x, w x * g x ∂μ| ≤ ∫ x, |w x * g x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, w x * |g x| ∂μ := by
          congr 1; funext x; rw [abs_mul, abs_of_nonneg (hw x)]
  · exact hMW

end ReputationExit

open ReputationExit MeasureTheory Set in
theorem solution {μ : Measure ℝ} (w g : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ) (hwg : Integrable (fun x => w x * g x) μ)
    (hMW : ∫ x, w x * |g x| ∂μ < ∫ x, w x ∂μ) :
    |(∫ x in S, w x * (1 + g x) ∂μ) / (∫ x, w x * (1 + g x) ∂μ) -
        (∫ x in S, w x ∂μ) / (∫ x, w x ∂μ)| ≤
      2 * (∫ x, w x * |g x| ∂μ) / ((∫ x, w x ∂μ) - ∫ x, w x * |g x| ∂μ) :=
  ReputationExit.ratio_perturbation_main w g S hS hw hwi hwg hMW
