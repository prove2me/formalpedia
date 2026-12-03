-- Prove2me | solution 2 for MindUploadDistributed.cross_shard_collision_merge
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:00:46.739555+00:00
-- url     : https://prove2.me/submissions/603f05c7-826f-4ef4-824a-247ee2ee54e8

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators

theorem solution {B : Type} [Fintype B] (x y : B → ℕ) :
    (∑ b, (x b + y b).choose 2) =
      (∑ b, (x b).choose 2) + (∑ b, (y b).choose 2) + ∑ b, x b * y b := by
  have hchoose (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
    induction a with
    | zero => simp
    | succ a ih =>
        simp only [Nat.succ_add, Nat.choose_succ_succ, Nat.choose_one_right, ih]
        ring
  simp only [hchoose, Finset.sum_add_distrib]
