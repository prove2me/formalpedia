-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_le_a14
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T05:02:39.775074+00:00
-- url     : https://prove2.me/submissions/1fc1af42-840b-400b-9c9c-55911f697e4c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_6e.hex_43.Thm_Helfgott_sum_vonMangoldt_le_a14_gap

open Finset
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 0

theorem solution (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ 1.0004 * y := by
  exact Helfgott.sum_vonMangoldt_le_a14_gap y hy
