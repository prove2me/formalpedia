-- Prove2me | solution 1 for GlobalTheory.LatIndex.cast_quad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:51:55.37786+00:00
-- url     : https://prove2.me/submissions/a10f942a-fda7-4cc8-a4d7-6d133bb6c94e

import Mathlib
open Matrix

theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    (((z ⬝ᵥ M *ᵥ z : ℤ)) : ℝ) =
      (fun i => (z i : ℝ)) ⬝ᵥ M.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (z i : ℝ)) := by
  simp [dotProduct, Matrix.mulVec, Int.cast_sum]
