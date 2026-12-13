-- Prove2me | solution 1 for Helfgott.weightSumBound_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T12:31:35.111708+00:00
-- url     : https://prove2.me/submissions/42cec94f-222a-4a13-afa8-57c9a5c941bd

import Mathlib
import Definitions.hex_e9.hex_fe.Def_LAMCERT

theorem solution :
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 20 →
      ∑ k ∈ Finset.Icc 2 n, |(ArithmeticFunction.vonMangoldt k : ℝ) - 1| ≤ 2 * ((n : ℝ) - 1) :=
  TernaryGoldbach.RSBounds.LambdaInputs.weightSumBound
