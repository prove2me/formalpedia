-- Prove2me | solution 1 for Suzuki2026.nm2_angle_n4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:10:35.375825+00:00
-- url     : https://prove2.me/submissions/c8679d1d-badf-43a3-a74f-720f1452f63d

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib
open Suzuki2026

open Matrix

theorem solution (t : ℝ) : AngleCond (theta4 t) := by
  unfold AngleCond theta4
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 : Complex.exp (2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [show 2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have h2 : Complex.exp (2 * ((t + Real.pi / 2 : ℝ) : ℂ) * Complex.I)
      = - Complex.exp (2 * (t : ℂ) * Complex.I) := by
    rw [show 2 * ((t + Real.pi / 2 : ℝ) : ℂ) * Complex.I = 2 * (t : ℂ) * Complex.I + Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [h1, h2]
  simp


