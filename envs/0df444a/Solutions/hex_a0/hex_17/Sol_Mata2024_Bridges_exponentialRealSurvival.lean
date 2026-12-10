-- Prove2me | solution 1 for Mata2024.Bridges.exponentialRealSurvival
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:44:42.631108+00:00
-- url     : https://prove2.me/submissions/d8adf62b-b482-4534-b8f3-2b3c81a0b071

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (r : ℝ) (hr : 0 < r) :
    (∀ t ≥ 0, expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-r*t))) ∧
      (∀ᵐ t ∂expMeasure r, 0 < t) := by
  let μ := expMeasure r
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hr
  have ht (t : ℝ) (ht : 0 ≤ t) : μ (Iic t) =
      ENNReal.ofReal (1-Real.exp (-r*t)) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
    unfold μ
    rw [← measureReal_def,← cdf_eq_real,cdf_expMeasure_eq hr,if_pos ht,ENNReal.toReal_ofReal]
    · simp [neg_mul]
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ht))
  refine ⟨fun t hs => ?_,?_⟩
  · have H := measure_compl (μ:=μ) (measurableSet_Iic (a:=t)) (measure_ne_top μ _)
    rw [compl_Iic,measure_univ,ht t hs] at H
    rw [H,← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hs)))]
    congr 1
    ring
  · have H : μ (Iic (0:ℝ)) = 0 := by simp [ht]
    exact (measure_eq_zero_iff_ae_notMem.mp H).mono (fun t h => lt_of_not_ge h)
