-- Prove2me | solution 1 for ChoresWMMS.claim_7_lambda_accounting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:59:25.565328+00:00
-- url     : https://prove2.me/submissions/9f6915fa-c053-4edc-95c0-aaa694c74804

import Mathlib

open Finset

theorem solution (W X : ℕ → ℝ) (G T : ℝ) (R : ℕ) (hR : 2 ≤ R)
    (hW : ∀ i, 0 ≤ W i)
    (hXW : ∀ i ∈ Icc 2 R, X i ≤ W i)
    (hXL : ∀ i ∈ Icc 2 R, X i ≤ ∑ j ∈ Ico 1 i, W j)
    (hG : G ≤ ∑ i ∈ Icc 1 R, W i)
    (hT : T ≤ ∑ i ∈ Icc 1 R, W i) :
    (∀ i ∈ Icc 2 R, i + 1 ≤ R →
      X (i + 1) ≤ (∑ j ∈ Ico 1 i, W j - X i) + 2 * W i) ∧
    T ≤ (∑ j ∈ Ico 1 R, W j - X R) + 2 * W R ∧
    G + ∑ i ∈ Icc 2 R, X i + T ≤ ∑ i ∈ Icc 1 R, W i + W 1 + ∑ i ∈ Icc 2 R, 2 * W i ∧
    ∑ i ∈ Icc 1 R, W i + W 1 + ∑ i ∈ Icc 2 R, 2 * W i ≤ ∑ i ∈ Icc 1 R, 3 * W i := by
  have hsplit : ∀ k, 1 ≤ k → ∑ j ∈ Icc 1 k, W j = W 1 + ∑ j ∈ Icc 2 k, W j := by
    intro k hk
    rw [← Finset.add_sum_Ioc_eq_sum_Icc hk]
    rfl
  have hIco : ∀ i, 1 ≤ i → ∑ j ∈ Ico 1 (i + 1), W j = ∑ j ∈ Ico 1 i, W j + W i := by
    intro i hi; exact sum_Ico_succ_top hi W
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi hiR
    have hi' := mem_Icc.1 hi
    have h1 := hXL (i + 1) (mem_Icc.2 ⟨by omega, hiR⟩)
    rw [hIco i (by omega)] at h1
    have h2 := hXW i hi
    linarith
  · have hIccIco : ∑ j ∈ Icc 1 R, W j = ∑ j ∈ Ico 1 R, W j + W R := by
      rw [← Finset.Ico_add_one_right_eq_Icc, hIco R (by omega)]
    have h2 := hXW R (mem_Icc.2 ⟨hR, le_refl R⟩)
    linarith
  · have hX : ∑ i ∈ Icc 2 R, X i ≤ ∑ i ∈ Icc 2 R, W i := sum_le_sum hXW
    have hs := hsplit R (by omega)
    rw [← mul_sum]
    linarith
  · have hs := hsplit R (by omega)
    rw [← mul_sum, ← mul_sum]
    have h0 : 0 ≤ ∑ i ∈ Icc 2 R, W i := sum_nonneg fun i _ => hW i
    have h1 := hW 1
    linarith
