-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.load_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:41.419403+00:00
-- url     : https://prove2.me/submissions/ecb7096a-27a5-42a8-9958-6f2bbdccdd82

import Mathlib

set_option autoImplicit false

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X μ) (n : ℝ) (hn : 1 < n)
    (hE : ∫ ω, X ω ∂μ ≤ 2 * n ^ 2) :
    μ.real {ω | 2 * n ^ 2 * Real.log n ^ 2 ≤ X ω} ≤ 1 / Real.log n ^ 2 := by
  have hl : 0 < Real.log n := Real.log_pos hn
  have hc : 0 < 2 * n ^ 2 * Real.log n ^ 2 := by positivity
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall hX0) hXi
    (2 * n ^ 2 * Real.log n ^ 2)
  rw [le_div_iff₀ (by positivity)]
  have h2 : 0 < 2 * n ^ 2 := by positivity
  nlinarith [measureReal_nonneg (μ := μ) (s := {ω | 2 * n ^ 2 * Real.log n ^ 2 ≤ X ω})]
