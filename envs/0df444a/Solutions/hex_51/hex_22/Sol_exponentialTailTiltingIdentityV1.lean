-- Prove2me | solution 1 for exponentialTailTiltingIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:46:52.620102+00:00
-- url     : https://prove2.me/submissions/0fee9c23-a8ee-4d85-aa56-30a08140ab6b

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (U : Measure ℝ) (ν x : ℝ) :
    (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-ν*(y-x)))
      ∂(U.withDensity (fun y => ENNReal.ofReal (Real.exp (ν*y))))) =
      ENNReal.ofReal (Real.exp (ν*x)) * U (Ioi x) := by
  have hF : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (ν*y))) :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (by fun_prop))
  have hG : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-ν*(y-x)))) :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp (by fun_prop))
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hF hG measurableSet_Ioi]
  have he (y : ℝ) :
      ENNReal.ofReal (Real.exp (ν*y)) * ENNReal.ofReal (Real.exp (-ν*(y-x))) =
        ENNReal.ofReal (Real.exp (ν*x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    ring_nf
  simp_rw [Pi.mul_apply,he]
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
