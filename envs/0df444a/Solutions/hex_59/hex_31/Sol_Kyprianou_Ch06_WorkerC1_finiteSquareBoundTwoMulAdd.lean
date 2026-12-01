-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.finiteSquareBoundTwoMulAdd
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T23:58:47.93672+00:00
-- url     : https://prove2.me/submissions/54a9f50a-3020-40c4-9726-de5ffbdac102

import Mathlib

theorem solution (x : Nat → Real)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    ∀ N, ((∑ i ∈ Finset.range N, x i)^2
      ≤ ∑ i ∈ Finset.range N, ((2*(i:Real)+1) * x i)) := by
  intro N
  induction N with
  | zero => simp
  | succ K ih =>
    have hle1 : (x K)^2 ≤ x K := by
      have h0K := h0 K
      have h1K := h1 K
      nlinarith [sq_nonneg (x K - 1), sq_nonneg (x K)]
    have hSNle : (∑ i ∈ Finset.range K, x i) ≤ (K : Real) := by
      calc ∑ i ∈ Finset.range K, x i
          ≤ ∑ _i ∈ Finset.range K, (1:Real) := by
            apply Finset.sum_le_sum
            intro i _
            exact h1 i
        _ = (K : Real) := by simp
    have hDnn : 0 ≤ x K := h0 K
    have hSKnn : 0 ≤ ∑ i ∈ Finset.range K, x i :=
      Finset.sum_nonneg (fun i _ => h0 i)
    have hsum_succ : (∑ i ∈ Finset.range (K+1), x i)
        = (∑ i ∈ Finset.range K, x i) + x K := Finset.sum_range_succ _ K
    have hsum_succ2 : (∑ i ∈ Finset.range (K+1), ((2*(i:Real)+1) * x i))
        = (∑ i ∈ Finset.range K, ((2*(i:Real)+1) * x i))
          + ((2*(K:Real)+1) * x K) := Finset.sum_range_succ _ K
    rw [hsum_succ, hsum_succ2]
    nlinarith [ih, hle1, hSNle, hDnn, hSKnn,
      mul_nonneg hSKnn hDnn, mul_le_mul_of_nonneg_right hSNle hDnn]
