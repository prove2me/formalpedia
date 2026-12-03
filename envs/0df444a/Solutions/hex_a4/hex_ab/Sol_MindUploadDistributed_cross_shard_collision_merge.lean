-- Prove2me | solution 1 for MindUploadDistributed.cross_shard_collision_merge
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:59:52.664252+00:00
-- url     : https://prove2.me/submissions/d7d2e97c-4c99-4b9f-bfed-0d79c10e28f8

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option autoImplicit false

theorem solution {B : Type} [Fintype B] (x y : B → ℕ) : (∑ b, (x b + y b).choose 2) = (∑ b, (x b).choose 2) + (∑ b, (y b).choose 2) + ∑ b, x b * y b := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  have h : ((x b + y b).choose 2 : ℚ) = ((x b).choose 2 : ℚ) + ((y b).choose 2 : ℚ) + (x b : ℚ) * (y b : ℚ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_add]
    ring
  exact_mod_cast h
