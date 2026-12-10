-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.fromCols_mul_fromBlocks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:55:06.11509+00:00
-- url     : https://prove2.me/submissions/5ca22eb5-19c8-4fef-bdf1-8827ad2273bb

import Mathlib
set_option autoImplicit false
noncomputable section

theorem solution {R : Type} [CommRing R] {n a b : ℕ} (P : Matrix (Fin n) (Fin a) R) (Q : Matrix (Fin n) (Fin b) R)
    (x : Matrix (Fin a) (Fin a) R) (y : Matrix (Fin a) (Fin b) R) (z : Matrix (Fin b) (Fin b) R) :
    Matrix.fromCols P Q * Matrix.fromBlocks x y 0 z = Matrix.fromCols (P * x) (P * y + Q * z) := by
  rw [Matrix.fromCols_mul_fromBlocks]
  simp
