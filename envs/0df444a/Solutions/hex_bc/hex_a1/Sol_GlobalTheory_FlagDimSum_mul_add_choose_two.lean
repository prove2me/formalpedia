-- Prove2me | solution 1 for GlobalTheory.FlagDimSum.mul_add_choose_two
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:44:59.057499+00:00
-- url     : https://prove2.me/submissions/6d6ea8de-abd3-4262-bc37-35fe51ace48e

import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem solution (p q : ℕ) :
    p * q + p.choose 2 + q.choose 2 = (p + q).choose 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [Nat.mul_succ, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.add_succ]
    rw [← ih]
    ac_rfl
