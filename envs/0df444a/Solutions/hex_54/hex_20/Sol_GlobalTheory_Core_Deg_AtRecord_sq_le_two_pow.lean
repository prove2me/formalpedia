-- Prove2me | solution 1 for GlobalTheory.Core.Deg.AtRecord.sq_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:42:50.838409+00:00
-- url     : https://prove2.me/submissions/29f33389-fe95-4213-a9f1-9b7a9b39ffed

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

theorem solution (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (2 : ℕ) k]
    nlinarith
