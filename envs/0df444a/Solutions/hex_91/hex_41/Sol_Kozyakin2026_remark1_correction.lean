-- Prove2me | solution 1 for Kozyakin2026.remark1_correction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:06:55.249519+00:00
-- url     : https://prove2.me/submissions/f39714b8-8538-48b1-9d05-79eeed1935b2

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib
open Kozyakin2026

theorem solution {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (hcase : (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A * B).det ≠ 0) ∨ (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (B * A).det ≠ 0))
    (A : ℕ → Matrix (Fin N) (Fin M) 𝕜) (B : ℕ → Matrix (Fin M) (Fin N) 𝕜)
    (hA : ∀ i, A i ∈ 𝒜) (hB : ∀ i, B i ∈ ℬ) (k : ℕ) (Bt : Matrix (Fin M) (Fin N) 𝕜)
    (hBt : Bt ∈ ℬ) : ∃ Q : Matrix (Fin N) (Fin N) 𝕜, Bt * segProd A B 0 k * Q = Bt := by
  classical
  rcases hcase with h | h
  · have hdet : ∀ j, IsUnit (segProd A B 0 j).det := by
      intro j
      induction j with
      | zero => simp [segProd]
      | succ j ih =>
        simp only [segProd, Matrix.det_mul]
        exact (isUnit_iff_ne_zero.2 (h _ (hA _) _ (hB _))).mul ih
    exact ⟨(segProd A B 0 k)⁻¹, by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet k), Matrix.mul_one]⟩
  · have key : ∀ j, ∀ Bt ∈ ℬ, ∃ Q : Matrix (Fin N) (Fin N) 𝕜, Bt * segProd A B 0 j * Q = Bt := by
      intro j
      induction j with
      | zero => intro Bt _; exact ⟨1, by simp [segProd]⟩
      | succ j ih =>
        intro Bt hBt
        obtain ⟨Q', hQ'⟩ := ih (B j) (hB j)
        have u1 : (B j * A j) * (B j * A j)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h _ (hA j) _ (hB j)))
        have u2 : (Bt * A j) * (Bt * A j)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h _ (hA j) _ hBt))
        refine ⟨Q' * A j * (B j * A j)⁻¹ * (Bt * A j)⁻¹ * Bt, ?_⟩
        simp only [segProd, zero_add]
        calc Bt * (A j * B j * segProd A B 0 j) * (Q' * A j * (B j * A j)⁻¹ * (Bt * A j)⁻¹ * Bt)
            = Bt * A j * ((B j * segProd A B 0 j * Q') * A j * (B j * A j)⁻¹) * (Bt * A j)⁻¹ * Bt := by
              simp only [Matrix.mul_assoc]
          _ = Bt * A j * ((B j * A j) * (B j * A j)⁻¹) * (Bt * A j)⁻¹ * Bt := by
              rw [hQ']
          _ = Bt := by rw [u1, Matrix.mul_one, u2]; exact Matrix.one_mul _
    exact key k Bt hBt


