-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_div_le_log_book
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:27:13.770504+00:00
-- url     : https://prove2.me/submissions/194d7fbf-bfb9-4608-817e-93c761669677

import Mathlib
import Theorems.hex_5c.hex_c4.Thm_Helfgott_sum_vonMangoldt_div_le_log

open Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt

theorem solution :
    ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤ Real.log x := by
  exact Helfgott.sum_vonMangoldt_div_le_log
