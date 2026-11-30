-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.compactificationSupport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:23:32.626345+00:00
-- url     : https://prove2.me/submissions/83c7002d-687b-49b8-970e-9011d91a9a12

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- The exponential image of a nonnegative measure is supported on the unit interval. -/
theorem solution
    (μ : Measure ℝ) (hs : μ (Iio 0) = 0) :
    Measure.map (fun v : ℝ => Real.exp (-v)) μ (Icc 0 1)ᶜ = 0 := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  apply measure_mono_null _ hs
  intro v hv
  by_contra! hn
  exact hv ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_not_gt hn))⟩
