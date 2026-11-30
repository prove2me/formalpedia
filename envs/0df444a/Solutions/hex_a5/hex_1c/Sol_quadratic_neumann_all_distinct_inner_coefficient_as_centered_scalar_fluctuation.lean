-- Prove2me | solution 1 for quadratic_neumann_all_distinct_inner_coefficient_as_centered_scalar_fluctuation
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-06-20T18:27:18.906618+00:00
-- url     : https://prove2.me/submissions/c7b14aa7-0692-48b9-81fa-97c647b0b6c2

import Definitions.hex_a8.hex_5b.Def_matrix_completion_neumann
open MatrixCompletion
open scoped Classical BigOperators

private theorem csf_apply {n₁ n₂ : Nat} (Omega : Finset (Fin n₁ × Fin n₂)) (p : ℝ)
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) (i : Fin n₁) (j : Fin n₂) :
    centeredSamplingFluctuation Omega p X i j
      = p⁻¹ * (centeredIndicator Omega p i j * X i j) := by
  unfold centeredSamplingFluctuation centeredIndicator
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, samplingProjection]
  by_cases hm : (i, j) ∈ Omega
  · simp only [hm, if_true]; ring
  · simp only [hm, if_false]; ring

theorem solution
    {n₁ n₂ r : Nat} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    (Omega3 : Finset (Fin n₁ × Fin n₂)) (S : SVD M r)
    (p : ℝ) (w1 w2 : Fin n₁ × Fin n₂) :
    quadraticAllDistinctInnerCoefficient Omega3 S p w1 w2 =
      matrixEntrySum
        (centeredSamplingFluctuation Omega3 p
          (quadraticAllDistinctInnerBaseMatrix S w1 w2)) := by
  unfold quadraticAllDistinctInnerCoefficient matrixEntrySum
  simp only [csf_apply, quadraticAllDistinctInnerBaseMatrix, Prod.mk.eta]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : w = w1 ∨ w = w2
  · simp [h]
  · rw [if_neg h, if_neg h]; ring
