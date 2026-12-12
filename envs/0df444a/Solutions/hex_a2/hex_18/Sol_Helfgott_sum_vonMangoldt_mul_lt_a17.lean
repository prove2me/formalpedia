-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_mul_lt_a17
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T05:03:37.630529+00:00
-- url     : https://prove2.me/submissions/bfbe4b2f-6405-4ca7-bd4e-6f8ad6ada0f2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_a8.hex_f8.Thm_Helfgott_sum_vonMangoldt_mul_lt_a17_gap

open Finset
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 0

theorem solution (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2 := by
  exact Helfgott.sum_vonMangoldt_mul_lt_a17_gap y hy
