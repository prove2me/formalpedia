-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_10_3_synthesis_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:45.572993+00:00
-- url     : https://prove2.me/submissions/b3aecc12-14a4-45f8-9222-ec0428dbb20e

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Matrix Finset

theorem solution :
    (∀ (r s : ℕ) (x : Fin r → Bool) (y : Fin s → Bool),
      2 * ((∑ i, (Fin.append x y i).toNat : ℕ) : ℤ) - (r + s : ℕ) =
        (2 * ((∑ i, (x i).toNat : ℕ) : ℤ) - r) + (2 * ((∑ i, (y i).toNat : ℕ) : ℤ) - s)) ∧
    (∀ {J : Type} (S : Finset J) (c : J → ℤ), 0 < ∑ j ∈ S, c j → ∃ j ∈ S, 0 < c j) ∧
    (∀ {J : Type} (S : Finset J) (c : J → ℤ), ∑ j ∈ S, c j < 0 → ∃ j ∈ S, c j < 0) ∧
    (∀ (r s w₁ w₂ : ℕ) (f : (Fin r → Bool) → ℂ) (g : (Fin s → Bool) → ℂ),
      (∀ x, f x ≠ 0 → ∑ i, (x i).toNat = w₁) → (∀ y, g y ≠ 0 → ∑ i, (y i).toNat = w₂) →
      ∀ x y, f x * g y ≠ 0 → ∑ i, (Fin.append x y i).toNat = w₁ + w₂) ∧
    (∀ s : ℂ, s ≠ 0 →
      s • !![(1 : ℂ), 0; 0, (s ^ 2)⁻¹] = !![s, 0; 0, s⁻¹] ∧
      (!![s, 0; 0, s⁻¹])ᵀ * !![(0 : ℂ), 1; 1, 0] * !![s, 0; 0, s⁻¹] = !![(0 : ℂ), 1; 1, 0]) ∧
    (∀ K W F : Matrix (Fin 2) (Fin 2) ℂ, IsUnit K.det → IsUnit W.det →
      (K * W)⁻¹ * (K * F) = W⁻¹ * F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s x y
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    push_cast; ring
  · intro J S c h
    by_contra hc; push Not at hc
    have := sum_nonpos (fun j hj => hc j hj); linarith
  · intro J S c h
    by_contra hc; push Not at hc
    have := sum_nonneg (fun j hj => hc j hj); linarith
  · intro r s w₁ w₂ f g hf hg x y hxy
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hf x (left_ne_zero_of_mul hxy), hg y (right_ne_zero_of_mul hxy)]
  · intro s hs
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
  · intro K W F hK hW
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left K F hK]
