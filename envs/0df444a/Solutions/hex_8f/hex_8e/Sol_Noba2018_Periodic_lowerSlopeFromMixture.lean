-- Prove2me | solution 1 for Noba2018.Periodic.lowerSlopeFromMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:26:50.713483+00:00
-- url     : https://prove2.me/submissions/db01d514-43ca-411d-9940-4eac160a24af

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- The nonnegative parts of the mixture kernel control the entire negative
part by the already-integrable inverse moment. The remaining constant is
strictly positive, so no stochastic monotonicity theorem is required. -/
theorem solution (μ : Measure ℝ) (G : ℝ → ℝ) (r C A θ b x : ℝ)
    (hr : 0 < r) (hC : 0 < C) (hA : 0 < A) (hθ : 0 < θ) (hbx : b ≤ x)
    (hG : ∀ t > 0, -(Real.exp (t*b)*C/t) ≤ G t)
    (hInv : IntegrableOn (fun t : ℝ => 1/t) (Ioi 0) μ)
    (hInt : IntegrableOn (fun t => Real.exp (-t*x)*G t) (Ioi 0) μ) :
    r*A/θ ≤ r*(A/θ + ∫ t in Ioi (0 : ℝ), 1/t ∂μ) +
      r*(∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ)/C := by
  have hmass : -(C*(∫ t in Ioi (0 : ℝ), 1/t ∂μ)) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ := by
    rw [← neg_mul,← integral_const_mul]
    refine setIntegral_mono_on (hInv.const_mul (-C)) hInt measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    have he : Real.exp (-t*x)*Real.exp (t*b) = Real.exp (-t*(x-b)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hExp : Real.exp (-t*(x-b)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht'.le) (sub_nonneg.mpr hbx))
    have hp : 0 ≤ C/t := div_nonneg hC.le ht'.le
    calc
      (-C)*(1/t) = -(C/t)*1 := by ring
      _ ≤ -(C/t)*Real.exp (-t*(x-b)) := mul_le_mul_of_nonpos_left hExp (neg_nonpos.mpr hp)
      _ = Real.exp (-t*x)*(-(Real.exp (t*b)*C/t)) := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hG t ht') (Real.exp_pos _).le
  have hh : -(C*(∫ t in Ioi (0 : ℝ), 1/t ∂μ))/C ≤
      (∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ)/C :=
    div_le_div_of_nonneg_right hmass hC.le
  have hex : -(C*(∫ t in Ioi (0 : ℝ), 1/t ∂μ))/C = -(∫ t in Ioi (0 : ℝ), 1/t ∂μ) := by
    field_simp [hC.ne']
  rw [hex] at hh
  have hx := mul_le_mul_of_nonneg_left hh hr.le
  let m := ∫ t in Ioi (0 : ℝ), 1/t ∂μ
  let k := ∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ
  change r*(-m) ≤ r*(k/C) at hx
  change r*A/θ ≤ r*(A/θ+m)+r*k/C
  calc
    _ = r*(A/θ+m)+r*(-m) := by ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact add_le_add_right hx _

#print axioms solution
