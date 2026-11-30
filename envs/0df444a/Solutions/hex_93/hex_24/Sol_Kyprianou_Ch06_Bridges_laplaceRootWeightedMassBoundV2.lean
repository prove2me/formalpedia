-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.laplaceRootWeightedMassBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:22:15.562279+00:00
-- url     : https://prove2.me/submissions/c08cae08-0d8d-4475-97ec-fac92de3284e

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false
theorem solution (x y : Real) (n : Nat)
    (hy : 0 < y) (hpow : y ^ n = x) :
    (n : Real) * (1-y) ≤ -Real.log x := by
  have hlog : Real.log x = (n : Real) * Real.log y := by
    rw [← hpow, Real.log_pow]
  have h := Real.log_le_sub_one_of_pos hy
  have hn : (0 : Real) ≤ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hn
  rw [hlog]
  linarith
