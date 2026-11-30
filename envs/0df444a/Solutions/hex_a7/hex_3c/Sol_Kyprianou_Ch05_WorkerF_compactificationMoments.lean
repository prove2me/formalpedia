-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.compactificationMoments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:26.449441+00:00
-- url     : https://prove2.me/submissions/0ddd361d-8efa-45bd-b65b-6b808726a452

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Exponential compactification converts Laplace transforms to moments. -/
theorem solution
    (μ : Measure ℝ) (n : ℕ) :
    (∫⁻ y, ENNReal.ofReal (y ^ n) ∂Measure.map (fun v : ℝ => Real.exp (-v)) μ) =
    (∫⁻ v, ENNReal.ofReal (Real.exp (-(n : ℝ)*v)) ∂μ) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro v
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  ring
