-- Prove2me | solution 1 for Liu2026.ip_right_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:23:34.6565+00:00
-- url     : https://prove2.me/submissions/2bda46a4-0c68-450a-b4e7-967316e6c533

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (p : ℕ) (X Z : Matrix (Fin p) (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) :
    ip (X * h) Z = ip X (Z * hᴴ) := by
  unfold ip
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Liu2026

