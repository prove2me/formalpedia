-- Prove2me | solution 1 for Helfgott.mertensSqrt_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:13:17.920131+00:00
-- url     : https://prove2.me/submissions/e4fd453f-d436-4d36-9317-b4d0145ebeb6

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_3b.hex_7a.Def_MERTCHAIN

theorem solution (n : ℕ) (hn1 : 33 ≤ n) (hn2 : n ≤ 10 ^ 9) :
    10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ) := by
  obtain ⟨hb, -⟩ := MoebiusCert.mertens_all (by simp [MoebiusCert.mert_zero])
  exact hb n (by omega) (by omega) hn1
