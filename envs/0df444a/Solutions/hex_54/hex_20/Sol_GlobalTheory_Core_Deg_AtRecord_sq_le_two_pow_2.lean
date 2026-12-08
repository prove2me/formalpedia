-- Prove2me | solution 2 for GlobalTheory.Core.Deg.AtRecord.sq_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:43:29.118916+00:00
-- url     : https://prove2.me/submissions/f29618da-3bf1-4be4-a758-24a7ebe82753

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2 : ℕ)]
    nlinarith [Nat.mul_le_mul_left n hn]
