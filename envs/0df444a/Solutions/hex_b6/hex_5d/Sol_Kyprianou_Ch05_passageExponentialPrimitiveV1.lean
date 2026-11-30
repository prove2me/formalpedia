-- Prove2me | solution 1 for Kyprianou.Ch05.passageExponentialPrimitiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:00:53.147423+00:00
-- url     : https://prove2.me/submissions/d8f5e297-15b5-4b66-8cfc-9c9d1a81fc47

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory
set_option autoImplicit false

/-- Integrate the exponential over a finite interval with unequal real transform parameters, in either ordering. -/
theorem solution (q beta z : ℝ) (h : q ≠ beta) :
    (∫ x in (0 : ℝ)..z, Real.exp ((beta - q) * x)) =
      (1 - Real.exp ((beta - q) * z)) / (q - beta) := by
  have hc : beta - q ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hd : q - beta ≠ 0 := sub_ne_zero.mpr h
  have hh := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := z) (c := beta - q) Real.exp hc
  rw [integral_exp] at hh
  simp only [mul_zero, Real.exp_zero, smul_eq_mul] at hh
  rw [hh]
  field_simp [hc, hd] <;> ring

