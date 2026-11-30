-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.tiltedTailDifferenceIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:50.496178+00:00
-- url     : https://prove2.me/submissions/3c9c59a2-f8d2-4731-a893-1ea60175de8c

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The shifted exponential difference is nonnegative and bounded by the integrable unshifted difference on the positive tail. -/
theorem solution
    (Pi : Measure ℝ) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hi : IntegrableOn (fun z : ℝ => Real.exp (a*z)-1) (Ioi 0) Pi) :
    IntegrableOn (fun z : ℝ => Real.exp (a*z)-Real.exp (a*u)) (Ioi u) Pi := by
  apply (hi.mono_set (Ioi_subset_Ioi hu)).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := u))] with z hz
  have hz' : u < z := hz
  have hn : 0 ≤ Real.exp (a*z)-Real.exp (a*u) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz'.le ha))
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  have h := Real.one_le_exp_iff.mpr (mul_nonneg ha hu)
  linarith
