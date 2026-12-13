-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exponentialConvolutionPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:52.838476+00:00
-- url     : https://prove2.me/submissions/246a66c1-c681-40ec-b228-8174ad35fdcf

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (p r b x : ℝ) (hne : p ≠ r) :
    (∫ t in b..x, Real.exp (r*(x-t))*Real.exp (p*t)) =
      (Real.exp (p*x)-Real.exp (p*b)*Real.exp (r*(x-b)))/(p-r) := by
  let G (t : ℝ) := Real.exp (r*x)*Real.exp ((p-r)*t)/(p-r)
  have hD (t : ℝ) : HasDerivAt G (Real.exp (r*(x-t))*Real.exp (p*t)) t := by
    have HH := ((((hasDerivAt_id t).const_mul (p-r)).exp).const_mul (Real.exp (r*x))).div_const (p-r)
    have h1 : (Real.exp (r*x)*(Real.exp ((p-r)*t)*(p-r)))/(p-r) =
        Real.exp (r*(x-t))*Real.exp (p*t) := by
      rw [← mul_assoc,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne),← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    simpa only [id_eq,mul_one,h1] using HH
  have hI : IntervalIntegrable (fun t => Real.exp (r*(x-t))*Real.exp (p*t)) volume b x :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (r*(x-t))*Real.exp (p*t))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) hI]
  dsimp only [G]
  rw [← sub_div,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1 <;> ring
