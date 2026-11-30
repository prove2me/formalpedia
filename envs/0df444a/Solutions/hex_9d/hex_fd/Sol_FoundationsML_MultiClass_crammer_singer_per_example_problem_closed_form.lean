-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_per_example_problem_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:54:36.844804+00:00
-- url     : https://prove2.me/submissions/b040e2e6-cd11-407f-9651-3dec399ae1ce

import Mathlib
import Theorems.hex_42.hex_80.Thm_FoundationsML_MultiClass_crammer_singer_reduced_qp_solution

open FoundationsML.MultiClass

open Finset in
theorem solution (k : ℕ) (hk : 1 ≤ k) (A : ℝ) (hA : 0 < A) (B : Fin k → ℝ) (y : Fin k) :
    let e : Fin k → ℝ := fun r => if r = y then 1 else 0
    let D : Fin k → ℝ := fun r => B r / A + e r
    (∃! θ : ℝ, ∑ r, min θ (D r) = ∑ r, D r - 1) ∧
    ∀ θ : ℝ, ∑ r, min θ (D r) = ∑ r, D r - 1 →
      let τs : Fin k → ℝ := fun r => min θ (D r) - B r / A
      (∀ r, τs r ≤ e r) ∧ ∑ r, τs r = 0 ∧
      ∀ τ : Fin k → ℝ, (∀ r, τ r ≤ e r) → ∑ r, τ r = 0 → τ ≠ τs →
        1 / 2 * A * ∑ r, τs r ^ 2 + ∑ r, B r * τs r < 1 / 2 * A * ∑ r, τ r ^ 2 + ∑ r, B r * τ r := by
  intro e D
  have he : ∑ r, e r = 1 := by simp [e]
  obtain ⟨hex, hmin⟩ := crammer_singer_reduced_qp_solution k hk D
  refine ⟨hex, fun θ hθ => ?_⟩
  intro τs
  -- completing the square
  have hsq : ∀ τ : Fin k → ℝ, 1 / 2 * A * ∑ r, τ r ^ 2 + ∑ r, B r * τ r =
      A / 2 * ∑ r, (τ r + B r / A) ^ 2 - ∑ r, B r ^ 2 / (2 * A) := by
    intro τ
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    field_simp; ring
  have hfeas1 : ∀ r, τs r ≤ e r := by
    intro r; simp only [τs, D]; linarith [min_le_right θ (B r / A + e r)]
  have hfeas2 : ∑ r, τs r = 0 := by
    simp only [τs]; rw [sum_sub_distrib, hθ]; simp only [D]; rw [sum_add_distrib, he]; ring
  refine ⟨hfeas1, hfeas2, fun τ hτ1 hτ2 hne => ?_⟩
  rw [hsq, hsq]
  set ν : Fin k → ℝ := fun r => τ r + B r / A with hν
  have hν1 : ∀ r, ν r ≤ D r := by intro r; simp only [hν, D]; linarith [hτ1 r]
  have hν2 : ∑ r, ν r = ∑ r, D r - 1 := by
    simp only [hν, D]; rw [sum_add_distrib, hτ2, sum_add_distrib, he]; ring
  have hνne : ν ≠ (fun r => min θ (D r)) := by
    intro h; apply hne; funext r
    have := congrFun h r
    simp only [hν] at this
    simp only [τs]; linarith
  have := hmin θ hθ ν hν1 hν2 hνne
  have e1 : ∑ r, (τs r + B r / A) ^ 2 = ∑ r, (min θ (D r)) ^ 2 := by
    refine sum_congr rfl fun r _ => ?_; simp only [τs]; ring
  rw [e1]
  have : A / 2 * ∑ r, min θ (D r) ^ 2 < A / 2 * ∑ r, ν r ^ 2 :=
    mul_lt_mul_of_pos_left this (by positivity)
  linarith
