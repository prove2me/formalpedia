-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonCountMGF
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:18:53.128592+00:00
-- url     : https://prove2.me/submissions/e7eef872-3df6-4e5d-97a7-85d0a8fe5278

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (a : ℝ≥0) (w : ℝ) :
    Integrable (fun n : ℕ => Real.exp (w*n)) (poissonMeasure a) ∧
    (∫ n : ℕ,Real.exp (w*n) ∂poissonMeasure a)=Real.exp ((a:ℝ)*(Real.exp w-1)) := by
  have hg (n : ℕ) :
      Real.exp (-(a:ℝ))*(a:ℝ)^n/(n.factorial:ℝ) * Real.exp (w*n) =
      Real.exp (-(a:ℝ))*((a:ℝ)*Real.exp w)^n/(n.factorial:ℝ) := by
    rw [mul_pow,← Real.exp_nat_mul]
    ring
  have hs : HasSum (fun n => Real.exp (-(a:ℝ))*((a:ℝ)*Real.exp w)^n/(n.factorial:ℝ))
      (Real.exp ((a:ℝ)*(Real.exp w-1))) := by
    have H : HasSum (fun n : ℕ => ((a:ℝ)*Real.exp w)^n/(n.factorial:ℝ))
        (Real.exp ((a:ℝ)*Real.exp w)) := by
      simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((a:ℝ)*Real.exp w)
    have HH := H.mul_left (Real.exp (-(a:ℝ)))
    rw [← Real.exp_add,show -(a:ℝ)+(a:ℝ)*Real.exp w=(a:ℝ)*(Real.exp w-1) by ring] at HH
    simpa only [mul_div_assoc] using HH
  constructor
  · rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),hg] using hs.summable
  · rw [integral_poissonMeasure]
    simpa only [smul_eq_mul,hg] using hs.tsum_eq
