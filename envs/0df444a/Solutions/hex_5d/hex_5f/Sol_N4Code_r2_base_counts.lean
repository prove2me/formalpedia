-- Prove2me | solution 1 for N4Code.r2_base_counts
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T14:43:57.841571+00:00
-- url     : https://prove2.me/submissions/1cd452b8-3961-4e68-b525-f6728d8dff82

import Mathlib.Data.Nat.Basic

theorem solution {A B C k : ℕ} (hk : 1 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + k + (k - 1)) (hsp : A - C ≤ 1) :
    A = k ∧ B = k ∧ C = k - 1 := by
  omega
