-- Prove2me | solution 1 for GlobalTheory.RealFockPos.det_ne_zero_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:56:20.395913+00:00
-- url     : https://prove2.me/submissions/34ff5b07-9f13-4158-a7c2-5014474fa7ce

import Mathlib
open Matrix
theorem solution {n : ℕ} {G B : Matrix (Fin n) (Fin n) ℂ} (h : Bᴴ * G * B = 1) :
    G.det ≠ 0 ∧ B.det ≠ 0 := by
  have := congrArg Matrix.det h
  rw [det_mul, det_mul, det_one] at this
  constructor <;> intro h0 <;> simp [h0] at this
