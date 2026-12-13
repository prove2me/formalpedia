-- Prove2me | solution 1 for Helfgott.smallMoebiusSum_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T07:08:34.244457+00:00
-- url     : https://prove2.me/submissions/1d34f0b4-bae3-4550-ac11-f163a93aa0c5

import Mathlib
import Definitions.hex_0f.hex_1a.Def_RS77

/-- Hypothesis (m) of `mobius003.tex`: the kernel-checked segment certificate
`MoebiusCert.Agg.msAll` gives `MBound n` for every `n < 602112` once the
invariant is initialised, which is exactly the claim. -/
theorem solution :
    ∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
      |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03 := by
  intro n h1 h2
  have hb := (MoebiusCert.Agg.msAll (by simp [MoebiusCert.MsInv, MoebiusCert.msum])).1
  exact hb n (by omega) (by omega) h1
