-- Prove2me | solution 1 for Liu2026.scalarOn_pscalar
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:19:32.972845+00:00
-- url     : https://prove2.me/submissions/8aeb0dc2-bb00-4fdc-aed4-5911a22347c0

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (n : ℕ) (Q : Matrix (Fin n) (Fin 2) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (h : ScalarOn Q A) : PScalar (Q * Qᴴ) A := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  calc Q * Qᴴ * A * (Q * Qᴴ) = Q * (Qᴴ * A * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
    _ = (c:ℂ) • (Q * Qᴴ) := by rw [hc]; simp [Matrix.mul_smul, Matrix.smul_mul]

end Liu2026

