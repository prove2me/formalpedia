-- Prove2me | solution 1 for GlobalTheory.RealFockPos.mul_eq_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:56:19.426548+00:00
-- url     : https://prove2.me/submissions/7503c45b-5a38-4545-81cb-ddc4b2b7dd19

import Mathlib
open Matrix
theorem solution {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hB : B.det ≠ 0) :
    A * B = B * (B⁻¹ * A * B) := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
