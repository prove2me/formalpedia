-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_div_ge_log_low_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T05:01:47.732614+00:00
-- url     : https://prove2.me/submissions/c7e3e308-eafb-4b56-a9f4-63751288e2c5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_a6.hex_73.Thm_Helfgott_mertens_lower_gap

open Finset
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 0

theorem solution (x : ℝ) (hx : 1 ≤ x) :
    Real.log x - Real.log (3 / √(2 : ℝ)) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by
  exact Helfgott.mertens_lower_gap x hx
