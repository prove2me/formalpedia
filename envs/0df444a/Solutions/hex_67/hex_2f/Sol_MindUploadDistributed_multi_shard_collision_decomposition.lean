-- Prove2me | solution 1 for MindUploadDistributed.multi_shard_collision_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:14.632163+00:00
-- url     : https://prove2.me/submissions/447d46ee-ee4b-407b-b8fa-1169f96d5f42

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
set_option autoImplicit false

theorem solution {B : Type} [Fintype B] (n : ℕ) (x : ℕ → B → ℕ) :
    (∑ b, (∑ i ∈ Finset.range n, x i b).choose 2) =
      (∑ i ∈ Finset.range n, ∑ b, (x i b).choose 2) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ∑ b, x i b * x j b := by
  have hsucc (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ k 1
  have hchoose (m k : ℕ) :
      (m + k).choose 2 = m.choose 2 + k.choose 2 + m * k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add, hsucc, hsucc, ih, Nat.succ_mul]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hscalar (k : ℕ) (f : ℕ → ℕ) :
      (∑ i ∈ Finset.range k, f i).choose 2 =
        (∑ i ∈ Finset.range k, (f i).choose 2) +
          ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, f i * f j := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      rw [hchoose, ih]
      simp only [Finset.sum_mul, Finset.mul_sum, Nat.mul_comm,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  simp_rw [hscalar]
  rw [Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_comm
  · calc
      (∑ b, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, x i b * x j b) =
          ∑ i ∈ Finset.range n, ∑ b, ∑ j ∈ Finset.range i, x i b * x j b :=
        Finset.sum_comm
      _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ∑ b, x i b * x j b := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
