-- Prove2me | solution 1 for N4Code.r1_base_cases
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T14:43:13.21181+00:00
-- url     : https://prove2.me/submissions/bc17e29e-f34a-450e-994c-9a4709de6373

import Mathlib.Data.Nat.Basic

theorem solution {A B C k : ℕ} (hk : 1 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + 1 + k + k) (hsp : A - C ≤ 3) :
    (A = k + 1 ∧ B = k ∧ C = k) ∨ (A = k + 1 ∧ B = k + 1 ∧ C = k - 1) ∨
      (A = k + 2 ∧ B = k ∧ C = k - 1) := by
  omega
