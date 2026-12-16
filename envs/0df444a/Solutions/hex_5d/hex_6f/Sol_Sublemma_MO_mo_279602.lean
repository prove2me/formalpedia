-- Prove2me | solution 1 for Sublemma.MO.mo_279602
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:40.353487+00:00
-- url     : https://prove2.me/submissions/5a8dd9a0-d926-468a-a85f-5e9ca5e4341e

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

theorem solution :
  let H (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k
  let S (N : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 N, z ^ (H n : ℂ)
  ∀ N : ℕ, (∀ z : ℂ, ‖z‖ = 1 → ‖S N z‖ ≤ N) ∧ ‖S N 1‖ = N := by
  intro H S N
  refine ⟨fun z hz => ?_, ?_⟩
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    calc ‖S N z‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Complex.norm_cpow_of_ne_zero hz0, hz]
          simp
      _ = N := by simp
  · unfold S
    simp [Complex.one_cpow]
