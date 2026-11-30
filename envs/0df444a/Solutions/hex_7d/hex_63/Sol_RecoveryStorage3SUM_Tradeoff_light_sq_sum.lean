-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.light_sq_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:59.309764+00:00
-- url     : https://prove2.me/submissions/bab119bb-0ad3-4bc4-8222-e4291ea85f28

import Mathlib

set_option autoImplicit false

theorem solution (A B U : Finset ℤ) (M : ℕ)
    (hM : ∀ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ≤ M) :
    ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ^ 2 ≤ M * (A.card * B.card) := by
  have hsum : ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ≤ A.card * B.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ A, ∑ s ∈ U, (if s - a ∈ B then 1 else 0)
        = ∑ a ∈ A, (U.filter (fun s => s - a ∈ B)).card := by
          simp_rw [Finset.card_filter]
      _ ≤ ∑ a ∈ A, B.card := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.card_le_card_of_injOn (fun s => s - a)
          · intro s hs
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at hs
            exact hs.2
          · intro x _ y _ h
            simp only at h
            linarith
      _ = A.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
  calc ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ^ 2
      ≤ ∑ s ∈ U, M * (A.filter (fun a => s - a ∈ B)).card := by
        apply Finset.sum_le_sum
        intro s hs
        rw [sq]
        exact Nat.mul_le_mul_right _ (hM s hs)
    _ = M * ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card := by rw [Finset.mul_sum]
    _ ≤ M * (A.card * B.card) := Nat.mul_le_mul_left _ hsum
