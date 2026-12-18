-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_mul_lt_a17_book
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:27:23.850724+00:00
-- url     : https://prove2.me/submissions/e1c1a824-b2b8-4213-b09d-81371c80ce82

import Mathlib
import Theorems.hex_a2.hex_18.Thm_Helfgott_sum_vonMangoldt_mul_lt_a17

open Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

theorem solution :
    ∀ y : ℝ, 2.5e7 ≤ y →
      ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2 := by
  exact Helfgott.sum_vonMangoldt_mul_lt_a17
