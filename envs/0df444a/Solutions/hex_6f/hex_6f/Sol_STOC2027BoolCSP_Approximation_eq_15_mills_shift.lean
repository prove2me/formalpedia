-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_15_mills_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:38:50.615581+00:00
-- url     : https://prove2.me/submissions/c61dab1c-f540-45da-a6a3-a94458d20a6d

import Mathlib
import Definitions.hex_aa.hex_36.Def_STOC2027BoolCSP_Approximation_Gaussian
import Definitions.hex_70.hex_4c.Def_STOC2027BoolCSP_Approximation_WSC_Tilt

open MeasureTheory ProbabilityTheory STOC2027BoolCSP.Approximation

private theorem normalCDF_eq_cdf' (x : ℝ) :
    WeakSimplex.normalCDF x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, measureReal_def, ← WeakSimplex.normalCDF_eq_measure_Iic,
    ENNReal.toReal_ofReal (WeakSimplex.normalCDF_pos x).le]

private theorem H_eq (z : ℝ) :
    z + phi z / cdf (gaussianReal 0 1) z = WeakSimplex.H z := by
  rw [← normalCDF_eq_cdf']
  rfl

private theorem normalPDF_neg' (x : ℝ) : WeakSimplex.normalPDF (-x) = WeakSimplex.normalPDF x := by
  simp only [WeakSimplex.normalPDF, gaussianPDFReal]
  congr 2
  ring

private theorem H_neg_le (t : ℝ) (ht : 0 < t) : WeakSimplex.H (-t) ≤ 1 / t := by
  have hl := WeakSimplex.mills_lower t ht
  have hc := WeakSimplex.normalCDF_pos (-t)
  have hp := WeakSimplex.normalPDF_pos t
  have hr : WeakSimplex.r (-t) ≤ t + 1 / t := by
    unfold WeakSimplex.r
    rw [normalPDF_neg', div_le_iff₀ hc]
    have : WeakSimplex.normalPDF t = (t + 1 / t) * (t / (1 + t ^ 2) * WeakSimplex.normalPDF t) := by
      field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  unfold WeakSimplex.H
  linarith

theorem solution :
    (∀ z : ℝ, 0 < z + phi z / cdf (gaussianReal 0 1) z) ∧
    ∀ b : ℝ, 0 < b → ∃ z : ℝ, z + phi z / cdf (gaussianReal 0 1) z = b := by
  refine ⟨fun z => by rw [H_eq]; exact WeakSimplex.H_pos z, fun b hb => ?_⟩
  simp_rw [H_eq]
  have hlo : WeakSimplex.H (-(1 / b)) ≤ b := by
    have := H_neg_le (1 / b) (by positivity)
    simpa using this
  have hhi : b ≤ WeakSimplex.H b := by
    unfold WeakSimplex.H; linarith [WeakSimplex.r_pos b]
  have hab : -(1 / b) ≤ b := by
    have : 0 < 1 / b := by positivity
    linarith
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hab WeakSimplex.continuous_H.continuousOn
    ⟨hlo, hhi⟩
  exact ⟨z, hz⟩
