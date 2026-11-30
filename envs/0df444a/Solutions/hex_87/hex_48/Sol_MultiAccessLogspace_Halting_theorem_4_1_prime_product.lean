-- Prove2me | solution 1 for MultiAccessLogspace.Halting.theorem_4_1_prime_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:48:52.083218+00:00
-- url     : https://prove2.me/submissions/559396d4-6331-4ce8-a283-6a78a9e53cbb

import Mathlib

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (4 * n) ^ (4 * n) < ∏ i ∈ Finset.Ico (4 * n) (8 * n), Nat.nth Nat.Prime i ∧
    ∏ i ∈ Finset.Ico (4 * n) (8 * n), Nat.nth Nat.Prime i ≤
      ∏ i ∈ Finset.range (8 * n), Nat.nth Nat.Prime i := by
  constructor
  · have hcard : (Finset.Ico (4 * n) (8 * n)).card = 4 * n := by simp; omega
    calc (4 * n) ^ (4 * n) = ∏ _i ∈ Finset.Ico (4 * n) (8 * n), 4 * n := by
            rw [Finset.prod_const, hcard]
      _ < ∏ i ∈ Finset.Ico (4 * n) (8 * n), Nat.nth Nat.Prime i := by
            apply Finset.prod_lt_prod_of_nonempty
            · intro i _; omega
            · intro i hi
              have := Nat.add_two_le_nth_prime i
              simp only [Finset.mem_Ico] at hi
              omega
            · exact Finset.nonempty_Ico.mpr (by omega)
  · apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i _ _; exact (Nat.prime_nth_prime i).one_lt.le
