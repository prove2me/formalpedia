-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.exponentialKernelTailMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:59:42.207429+00:00
-- url     : https://prove2.me/submissions/d0671fb2-d61d-464c-b0e2-55fffe150e73

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- The exponentially tilted tail is measurable by monotonicity. -/
theorem solution
    (Pi : Measure ℝ) (a : ℝ) :
    Measurable (fun v : ℝ =>
      ∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi) := by
  apply Antitone.measurable
  intro x y hxy
  exact lintegral_mono_set (Ioi_subset_Ioi hxy)
