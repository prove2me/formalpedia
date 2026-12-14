-- Prove2me | solution 1 for CatalyticNC2.three_matrix_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:05:48.041193+00:00
-- url     : https://prove2.me/submissions/5d662e8d-426c-4e0d-8eba-f9a92deb3262

import Mathlib
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
open CatalyticNC2

theorem solution {W : ℕ}
    (M₀ M₁ M₂ Y₀ Y₁ Y₂ : Matrix (Fin W) (Fin W) (ZMod 2)) :
    (M₀ * Y₁ * Y₂ + Y₀ * M₁ * Y₂ + Y₀ * Y₁ * M₂) +
      (M₀ * (Y₁ + M₁) * (Y₂ + M₂) + (Y₀ + M₀) * M₁ * (Y₂ + M₂) +
        (Y₀ + M₀) * (Y₁ + M₁) * M₂) =
      M₀ * M₁ * M₂ := by
  have h2 : ∀ X : Matrix (Fin W) (Fin W) (ZMod 2), X + X = 0 := by
    intro X
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    exact CharTwo.add_self_eq_zero _
  have key : (M₀ * Y₁ * Y₂ + Y₀ * M₁ * Y₂ + Y₀ * Y₁ * M₂) +
      (M₀ * (Y₁ + M₁) * (Y₂ + M₂) + (Y₀ + M₀) * M₁ * (Y₂ + M₂) +
        (Y₀ + M₀) * (Y₁ + M₁) * M₂) =
      M₀ * M₁ * M₂ +
        ((M₀ * Y₁ * Y₂ + Y₀ * M₁ * Y₂ + Y₀ * Y₁ * M₂ + M₀ * Y₁ * M₂ + M₀ * M₁ * Y₂ +
            Y₀ * M₁ * M₂ + M₀ * M₁ * M₂) +
          (M₀ * Y₁ * Y₂ + Y₀ * M₁ * Y₂ + Y₀ * Y₁ * M₂ + M₀ * Y₁ * M₂ + M₀ * M₁ * Y₂ +
            Y₀ * M₁ * M₂ + M₀ * M₁ * M₂)) := by
    simp only [mul_add, add_mul]
    abel
  rw [key, h2, add_zero]
