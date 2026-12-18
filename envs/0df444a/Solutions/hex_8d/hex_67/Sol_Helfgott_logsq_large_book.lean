-- Prove2me | solution 1 for Helfgott.logsq_large_book
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:26:53.764332+00:00
-- url     : https://prove2.me/submissions/af850140-0f74-4ce4-9176-767623683588

import Mathlib
import Theorems.hex_38.hex_c2.Thm_Helfgott_sum_log_sq_primes_le_book2

open Finset

theorem solution (y : ℝ) (hy : 50000000 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤
      1 / 2 * y * Real.log y := by
  exact Helfgott.sum_log_sq_primes_le_book2 (by linarith)
