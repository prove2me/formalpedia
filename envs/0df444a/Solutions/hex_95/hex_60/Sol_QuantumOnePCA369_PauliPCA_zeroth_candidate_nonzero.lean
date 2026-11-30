-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.zeroth_candidate_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:35:07.080578+00:00
-- url     : https://prove2.me/submissions/c0701276-9807-40ff-ac6e-3fc1e037cb35

import Mathlib
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.NZaux
theorem proj_sq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ut : Matrix n m ℂ) (hU : Utᴴ * Ut = 1) :
    (1 - Ut * Utᴴ)ᴴ * (1 - Ut * Utᴴ) = 1 - Ut * Utᴴ := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  have : Ut * Utᴴ * (Ut * Utᴴ) = Ut * Utᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Utᴴ, hU, Matrix.one_mul]
  rw [this]; abel
theorem quad_split {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ut : Matrix n m ℂ) (hU : Utᴴ * Ut = 1) (ψ : n → ℂ) :
    star ψ ⬝ᵥ ψ = star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ) +
      star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) := by
  have h1 : star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ) = star ψ ⬝ᵥ ((Ut * Utᴴ) *ᵥ ψ) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, Matrix.mulVec_mulVec]
  have h2 : star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) =
      star ψ ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ) := by
    rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, proj_sq Ut hU]
  rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
theorem re_self_nonneg {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  have := dotProduct_star_self_nonneg x
  exact (Complex.nonneg_iff.1 this).1
theorem candidate_nonzero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ut : Matrix n m ℂ) (hU : Utᴴ * Ut = 1) (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hlt : (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re < 1) :
    (star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ)).re =
        1 - (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re ∧
      Utᴴ *ᵥ ψ ≠ 0 ∧ (Ut * Utᴴ) *ᵥ ψ ≠ 0 := by
  have hsplit := congrArg Complex.re (quad_split Ut hU ψ)
  rw [hψ, Complex.add_re, Complex.one_re] at hsplit
  have h1 : (star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ)).re =
      1 - (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re := by linarith
  have hne : Utᴴ *ᵥ ψ ≠ 0 := by
    intro h0
    rw [h0, star_zero, zero_dotProduct, Complex.zero_re] at h1
    linarith
  refine ⟨h1, hne, ?_⟩
  intro h0
  apply hne
  have : Utᴴ *ᵥ ((Ut * Utᴴ) *ᵥ ψ) = Utᴴ *ᵥ ψ := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [← this, h0, mulVec_zero]
end QuantumOnePCA369.PauliPCA.NZaux
open Matrix in
theorem solution :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (Ut : Matrix n m ℂ), Utᴴ * Ut = 1 → ∀ (ψ : n → ℂ), star ψ ⬝ᵥ ψ = 1 → (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re < 1 → (star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ)).re = 1 - (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re ∧ Utᴴ *ᵥ ψ ≠ 0 ∧ (Ut * Utᴴ) *ᵥ ψ ≠ 0 := by
  intro n m _ _ _ _ Ut hU ψ hψ hlt
  exact QuantumOnePCA369.PauliPCA.NZaux.candidate_nonzero Ut hU ψ hψ hlt
