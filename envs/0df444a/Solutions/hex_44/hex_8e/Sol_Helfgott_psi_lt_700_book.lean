-- Prove2me | solution 1 for Helfgott.psi_lt_700_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T03:33:13.88406+00:00
-- url     : https://prove2.me/submissions/282f4ba7-7bc4-4d97-bd74-e227338c09cf

import Mathlib
import Definitions.hex_e7.hex_ea.Def_Helfgott_LambdaHelpers2
import Definitions.hex_5d.hex_a3.Def_Helfgott_SmallPsi700
open Finset
open scoped ArithmeticFunction.vonMangoldt BigOperators

noncomputable section

theorem solution {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 700) :
    ∑ m ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) < 1.03883 * n := by
  simpa [Helfgott.psiN] using (TernaryGoldbach.Prelim.Small.psi_lt_small_700 h1 h2)
