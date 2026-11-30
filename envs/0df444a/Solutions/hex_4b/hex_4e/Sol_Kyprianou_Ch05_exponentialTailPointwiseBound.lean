-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialTailPointwiseBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:45.902863+00:00
-- url     : https://prove2.me/submissions/ba7f873c-8abe-44a2-ad56-d7e5cf528379

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

/-- Exponential decay outside a cutoff. -/
theorem solution (theta s delta z : Real) (ht : s ≤ theta) (hz : delta ≤ z) :
    Real.exp (-theta*z) ≤ Real.exp (-(theta-s)*delta)*Real.exp (-s*z) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hz)]
