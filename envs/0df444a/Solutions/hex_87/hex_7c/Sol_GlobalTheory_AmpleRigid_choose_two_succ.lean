-- Prove2me | solution 1 for GlobalTheory.AmpleRigid.choose_two_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:31:23.023515+00:00
-- url     : https://prove2.me/submissions/9a8d4057-2896-4b5a-8d80-db76c709e0df

import Mathlib

theorem solution (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
