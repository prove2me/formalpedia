-- Prove2me | solution 1 for ArbSlowFP.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:45:08.399521+00:00
-- url     : https://prove2.me/submissions/313667db-995c-4072-8c22-2e7f2521e5fc

import Mathlib
import Definitions.hex_35.hex_8b.Def_ArbSlowFP_tblD

section
open Matrix

namespace ArbSlowFP.Dev.L65

theorem exists_right_inv {w : ℕ} {α : Type*} [Fintype α] (N : Matrix (Fin w) α ℚ)
    (hN : N.rank = w) : ∃ B : Matrix α (Fin w) ℚ, N * B = 1 := by
  classical
  have hsurj : Function.Surjective N.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have : Module.finrank ℚ (LinearMap.range N.mulVecLin) = w := hN
    rw [this]; simp
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective N.mulVecLin
    (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have : (LinearMap.toMatrix' (N.mulVecLin ∘ₗ g)) = 1 := by rw [hg]; simp
  rw [LinearMap.toMatrix'_comp] at this
  have h2 : LinearMap.toMatrix' N.mulVecLin = N := LinearMap.toMatrix'_toLin' N
  rwa [h2] at this

end ArbSlowFP.Dev.L65

namespace ArbSlowFP

theorem chk_lemma_6_5 {w : ℕ} {α ρ : Type*} [Fintype α] [Fintype ρ]
    (X : Matrix α (Fin w) ℚ) (M : Matrix ρ (Fin w) ℚ) (hX : X.rank = w) (hM : M.rank = w)
    (D : Matrix α (Fin w) ℚ) (Q : Matrix ρ (Fin w) ℚ) :
    ((∃ P : Matrix α ρ ℚ, P * M = D ∧ Pᵀ * X = Q) ↔ Dᵀ * X = Mᵀ * Q) ∧
    ∀ (LX : Matrix α (Fin w) ℚ) (RM : Matrix (Fin w) ρ ℚ) (P₀ : Matrix α ρ ℚ),
      Xᵀ * LX = 1 → RM * M = 1 → Dᵀ * X = Mᵀ * Q →
        couplingP P₀ D Q X M LX RM * M = D ∧ (couplingP P₀ D Q X M LX RM)ᵀ * X = Q := by
  have key : ∀ (LX : Matrix α (Fin w) ℚ) (RM : Matrix (Fin w) ρ ℚ) (P₀ : Matrix α ρ ℚ),
      Xᵀ * LX = 1 → RM * M = 1 → Dᵀ * X = Mᵀ * Q →
        couplingP P₀ D Q X M LX RM * M = D ∧ (couplingP P₀ D Q X M LX RM)ᵀ * X = Q := by
    intro LX RM P₀ h1 h2 h3
    have h1' : LXᵀ * X = 1 := by
      have := congrArg Matrix.transpose h1
      simpa [Matrix.transpose_mul] using this
    have h3' : Qᵀ * M = Xᵀ * D := by
      have := congrArg Matrix.transpose h3
      simpa [Matrix.transpose_mul] using this.symm
    have hE : (Q - P₀ᵀ * X)ᵀ * M = Xᵀ * (D - P₀ * M) := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        h3', Matrix.mul_sub, Matrix.mul_assoc]
    constructor
    · show (P₀ + (D - P₀ * M) * RM + LX * ((Q - P₀ᵀ * X)ᵀ - Xᵀ * (D - P₀ * M) * RM)) * M = D
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, h2, Matrix.mul_one, Matrix.mul_assoc,
        Matrix.sub_mul, hE, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one, sub_self,
        Matrix.mul_zero, add_zero]
      abel
    · show (P₀ + (D - P₀ * M) * RM + LX * ((Q - P₀ᵀ * X)ᵀ - Xᵀ * (D - P₀ * M) * RM))ᵀ * X = Q
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
        Matrix.transpose_transpose]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc RMᵀ, Matrix.mul_assoc (Q - P₀ᵀ * X - _), h1', Matrix.mul_one]
      abel
  refine ⟨⟨?_, ?_⟩, key⟩
  · rintro ⟨P, h1, h2⟩
    rw [← h1, ← h2, Matrix.transpose_mul, Matrix.mul_assoc]
  · intro h
    obtain ⟨LX', hL⟩ := Dev.L65.exists_right_inv Xᵀ (by rw [Matrix.rank_transpose]; exact hX)
    obtain ⟨RM', hR⟩ := Dev.L65.exists_right_inv Mᵀ (by rw [Matrix.rank_transpose]; exact hM)
    have hR' : RM'ᵀ * M = 1 := by
      have := congrArg Matrix.transpose hR
      simpa [Matrix.transpose_mul] using this
    exact ⟨_, (key LX' RM'ᵀ 0 hL hR' h)⟩
end ArbSlowFP
end

theorem solution : type_of% @ArbSlowFP.chk_lemma_6_5 := @ArbSlowFP.chk_lemma_6_5
