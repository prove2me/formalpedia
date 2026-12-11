-- Prove2me | solution 1 for GlobalTheory.LevelLatticeCong.cong_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:10:34.715807+00:00
-- url     : https://prove2.me/submissions/30e4f9b9-62fe-4951-be3f-bb9f985dcdd4

import Mathlib
open scoped Matrix

theorem solution {R : Type} [CommRing R] {n : ℕ} (K : Matrix (Fin n) (Fin n) R) (t : R) (M : ℕ)
    {u₁ u₂ y₁ y₂ : Fin n → R} (f₁ : t • (K *ᵥ u₁ - u₁) = M • y₁) (f₂ : t • (K *ᵥ u₂ - u₂) = M • y₂) :
    t • (K *ᵥ (u₁ + u₂) - (u₁ + u₂)) = M • (y₁ + y₂) := by
  have : K *ᵥ (u₁ + u₂) - (u₁ + u₂) = (K *ᵥ u₁ - u₁) + (K *ᵥ u₂ - u₂) := by
    rw [Matrix.mulVec_add]; abel
  rw [this, smul_add, f₁, f₂, smul_add]
