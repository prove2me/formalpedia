-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_box_generator_inequality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:23:37.787668+00:00
-- url     : https://prove2.me/submissions/9bec114e-a3d0-41c3-95a5-2f95097f1eb0

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false

theorem solution (v g d j : ℝ → ℝ) (σ c q e x : ℝ) (he : 0 < e)
    (hv : IntervalIntegrable v volume (x+e) (x+2*e))
    (hg : IntervalIntegrable g volume (x+e) (x+2*e))
    (hd : IntervalIntegrable d volume (x+e) (x+2*e))
    (hj : IntervalIntegrable j volume (x+e) (x+2*e))
    (hH : ∀ t ∈ Icc (x+e) (x+2*e), σ^2/2*d t+c*g t+j t ≤ q*v t)
    (hG : ∀ t ∈ Icc (x+e) (x+2*e), 1 ≤ g t) :
    1 ≤ (∫ t in (x+e)..(x+2*e), g t)/e ∧
    σ^2/2*((∫ t in (x+e)..(x+2*e), d t)/e) +
        c*((∫ t in (x+e)..(x+2*e), g t)/e) +
        ((∫ t in (x+e)..(x+2*e), j t)/e) ≤
          q*((∫ t in (x+e)..(x+2*e), v t)/e) := by
  have ha : x+e ≤ x+2*e := by linarith
  constructor
  · rw [le_div_iff₀ he,one_mul]
    have h₀ : (∫ _t in (x+e)..(x+2*e), (1 : ℝ)) = e := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul,mul_one]
      ring
    nth_rewrite 1 [← h₀]
    exact intervalIntegral.integral_mono_on ha intervalIntegrable_const hg hG
  · have H := intervalIntegral.integral_mono_on ha
        (((hd.const_mul _).add (hg.const_mul _)).add hj) (hv.const_mul q) hH
    have H₁ := intervalIntegral.integral_add ((hd.const_mul (σ^2/2)).add (hg.const_mul c)) hj
    have H₂ := intervalIntegral.integral_add (hd.const_mul (σ^2/2)) (hg.const_mul c)
    rw [H₁,H₂,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at H
    have H' := div_le_div_of_nonneg_right H he.le
    simpa only [add_div,mul_div_assoc] using H'
