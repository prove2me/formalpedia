-- Prove2me | solution 1 for Helfgott.mertens_small_cert_gap
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T06:11:51.77863+00:00
-- url     : https://prove2.me/submissions/6f02e26f-b632-4d01-9f1c-9a8703d6f93d

import Mathlib
import Definitions.hex_f5.hex_ae.Def_Helfgott_SmallMertensLowerPub

open Finset
open scoped ArithmeticFunction.vonMangoldt

theorem solution {N : ℕ} (h1 : 3 ≤ N) (h2 : N ≤ 10 ^ 4) :
    Real.log (N + 1) - Real.log (3 / √(2 : ℝ)) ≤
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ) / n := by
  exact TernaryGoldbach.Prelim.MertWalk.mertens_lower_le h1 h2
