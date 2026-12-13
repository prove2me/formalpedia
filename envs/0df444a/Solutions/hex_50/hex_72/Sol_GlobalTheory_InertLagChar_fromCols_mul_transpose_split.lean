-- Prove2me | solution 1 for GlobalTheory.InertLagChar.fromCols_mul_transpose_split
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:40:54.864466+00:00
-- url     : https://prove2.me/submissions/f7b211d8-27fc-4362-bf2f-9b0497b6205e

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {R : Type} [CommRing R] {a b : Type} [Fintype a] (u : Matrix a b R) (P : Matrix (a ⊕ a) (a ⊕ a) R) : Matrix.fromCols uᵀ (0 : Matrix b a R) * Pᵀ = Matrix.fromCols (P.toBlocks₂₁ * u)ᵀ (P.toBlocks₂₁ * u)ᵀ + Matrix.fromCols ((P.toBlocks₁₁ - P.toBlocks₂₁) * u)ᵀ 0 := by
  ext i j
  rcases j with j | j <;>
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Fintype.sum_sum_type]
  all_goals (simp only [mul_sub, Finset.sum_sub_distrib]; ring)
