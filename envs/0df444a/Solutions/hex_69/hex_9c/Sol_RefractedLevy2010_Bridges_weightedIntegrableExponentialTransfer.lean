-- Prove2me | solution 1 for RefractedLevy2010.Bridges.weightedIntegrableExponentialTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:07:53.898529+00:00
-- url     : https://prove2.me/submissions/4537e3fa-1bea-4031-9c05-ee7a06848780

import Mathlib
open MeasureTheory Set Filter
noncomputable section

theorem solution (J : ℝ → ℝ) (hM : Measurable J) (r θ t : ℝ)
    (hJ : IntegrableOn (fun z=>Real.exp (-r*z)*J z) (Ioi 0)) :
    IntegrableOn (fun z=>Real.exp (-θ*z)*J z) (Ioc 0 t) ∧
    (r≤θ → IntegrableOn (fun z=>Real.exp (-θ*z)*J z) (Ioi 0)) := by
  let C := Real.exp (|r-θ| * max t 0)
  have hMs : Measurable (fun z=>Real.exp (-θ*z)*J z) :=
    ((measurable_id.const_mul (-θ)).exp.mul hM)
  constructor
  · apply ((hJ.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) t ⊆ Ioi 0)).abs.const_mul C).mono'
      hMs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
    have hz0 : 0≤z := hz.1.le
    have hB : (r-θ)*z≤|r-θ| * max t 0 :=
      (mul_le_mul_of_nonneg_right (le_abs_self (r-θ)) hz0).trans
        (mul_le_mul_of_nonneg_left (hz.2.trans (le_max_left t 0)) (abs_nonneg _))
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hE : Real.exp (-θ*z)=Real.exp ((r-θ)*z)*Real.exp (-r*z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hE,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) (by positivity)
  · intro hrθ
    apply hJ.abs.mono' hMs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with z hz
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrθ) (mem_Ioi.mp hz).le)) (abs_nonneg _)
