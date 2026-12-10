-- Prove2me | solution 1 for Mata2024.Bridges.scaledExponentialFromTails
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:32:41.193143+00:00
-- url     : https://prove2.me/submissions/a94f73f2-11aa-47fe-9a27-52b7c2914341

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) (hr : 0 < r)
    (h : ∀ t ≥ 0, μ (Ioi t) = μ univ*ENNReal.ofReal (Real.exp (-r*t))) :
    μ = (μ univ) • expMeasure r := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have E (t : ℝ) : expMeasure r (Iic t) =
      ENNReal.ofReal (if 0 ≤ t then 1-Real.exp (-r*t) else 0) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [← measureReal_def,← cdf_eq_real,cdf_expMeasure_eq hr,ENNReal.toReal_ofReal]
    · simp [neg_mul]
    · split_ifs with h
      · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) h))
      · exact le_rfl
  have hZero : μ (Iic (0:ℝ))=0 := by
    have H := h 0 le_rfl
    simp at H
    have hC := measure_compl (μ := μ) measurableSet_Ioi (measure_ne_top _ (Ioi (0:ℝ)))
    rw [compl_Ioi,H,tsub_self] at hC
    exact hC
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.smul_apply,smul_eq_mul,E]
  by_cases ht : 0 ≤ t
  · rw [if_pos ht]
    have hC := measure_compl (μ := μ) (measurableSet_Ioi (a := t)) (measure_ne_top _ (Ioi t))
    rw [compl_Ioi,h t ht] at hC
    rw [hC]
    calc
      _ = μ univ * (1-ENNReal.ofReal (Real.exp (-r*t))) := by rw [ENNReal.mul_sub (fun _ _ => measure_ne_top μ univ),mul_one]
      _ = _ := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
  · rw [if_neg ht,ENNReal.ofReal_zero,mul_zero]
    exact le_antisymm ((measure_mono (Iic_subset_Iic.mpr (le_of_not_ge ht))).trans_eq hZero) bot_le
