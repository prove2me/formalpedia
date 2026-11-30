-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.finite_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:25:22.677137+00:00
-- url     : https://prove2.me/submissions/7f317c64-3625-4742-bcf7-7a28a7f6a58c

import Mathlib
set_option autoImplicit false
theorem solution {α : Type} (Ω : Finset α) (X : α → ℝ) (hX : ∀ ω ∈ Ω, 0 ≤ X ω) (t : ℝ) :
    t * ((Ω.filter (fun ω => t ≤ X ω)).card : ℝ) ≤ ∑ ω ∈ Ω, X ω := by
  classical
  calc t * ((Ω.filter (fun ω => t ≤ X ω)).card : ℝ) = ∑ _ω ∈ Ω.filter (fun ω => t ≤ X ω), t := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ω ∈ Ω.filter (fun ω => t ≤ X ω), X ω := by
        apply Finset.sum_le_sum
        intro ω hω
        exact (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω ∈ Ω, X ω := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro ω hω _
        exact hX ω hω
