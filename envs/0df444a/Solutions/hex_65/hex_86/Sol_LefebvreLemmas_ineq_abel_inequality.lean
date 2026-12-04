-- Prove2me | solution 1 for LefebvreLemmas.ineq_abel_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:44:39.335847+00:00
-- url     : https://prove2.me/submissions/4aebf75a-4dd1-43cc-9893-5d01d25e887f

import Mathlib

set_option autoImplicit false

theorem solution (a b : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (m M : ℝ)
    (hb : ∀ k, b (k + 1) ≤ b k) (hb0 : ∀ k, 0 ≤ b k)
    (hS : ∀ k, 1 ≤ k → k ≤ n →
      m ≤ ∑ j ∈ Finset.range k, a j ∧ ∑ j ∈ Finset.range k, a j ≤ M) :
    m * b 0 ≤ ∑ k ∈ Finset.range n, a k * b k ∧ ∑ k ∈ Finset.range n, a k * b k ≤ M * b 0 := by
  -- Abel summation
  have hid : ∀ N, ∑ k ∈ Finset.range N, a k * b k =
      ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1)) +
        (∑ j ∈ Finset.range N, a j) * b N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ (fun k => a k * b k),
        Finset.sum_range_succ (fun k => (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1))),
        Finset.sum_range_succ a N, ih]
      ring
  have htel : ∑ k ∈ Finset.range n, (b k - b (k + 1)) = b 0 - b n := Finset.sum_range_sub' b n
  have hd : ∀ k ∈ Finset.range n, 0 ≤ b k - b (k + 1) := fun k _ => sub_nonneg.2 (hb k)
  have hSk : ∀ k ∈ Finset.range n, m ≤ ∑ j ∈ Finset.range (k + 1), a j ∧
      ∑ j ∈ Finset.range (k + 1), a j ≤ M := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact hS (k + 1) (by omega) (by omega)
  have hSn := hS n hn le_rfl
  rw [hid n]
  constructor
  · have h1 : ∑ k ∈ Finset.range n, m * (b k - b (k + 1)) ≤
        ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1)) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hSk k hk).1 (hd k hk)
    rw [← Finset.mul_sum, htel] at h1
    have h2 : m * b n ≤ (∑ j ∈ Finset.range n, a j) * b n :=
      mul_le_mul_of_nonneg_right hSn.1 (hb0 n)
    nlinarith
  · have h1 : ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1)) ≤
        ∑ k ∈ Finset.range n, M * (b k - b (k + 1)) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hSk k hk).2 (hd k hk)
    rw [← Finset.mul_sum, htel] at h1
    have h2 : (∑ j ∈ Finset.range n, a j) * b n ≤ M * b n :=
      mul_le_mul_of_nonneg_right hSn.2 (hb0 n)
    nlinarith
