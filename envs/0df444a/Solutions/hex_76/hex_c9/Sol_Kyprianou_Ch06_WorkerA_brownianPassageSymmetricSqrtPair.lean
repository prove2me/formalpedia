-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.brownianPassageSymmetricSqrtPair
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:22:07.009546+00:00
-- url     : https://prove2.me/submissions/f445ab14-29b5-4c89-b17c-fe66ffe1e332

import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic
open Complex
set_option autoImplicit false

/-- The two Brownian-passage square roots add to twice the real square root. -/
theorem solution (xi : Real) :
    Complex.sqrt ((-2 : Complex)*Complex.I*(xi : Complex)) +
      Complex.sqrt ((-2 : Complex)*Complex.I*((-xi : Real) : Complex)) =
      (2 * Real.sqrt |xi| : Real) := by
  let z : Complex := (-2 : Complex)*Complex.I*(xi : Complex)
  let w : Complex := (-2 : Complex)*Complex.I*((-xi : Real) : Complex)
  have hzre : z.re = 0 := by simp [z,Complex.mul_re,Complex.mul_im]
  have hwre : w.re = 0 := by simp [w,Complex.mul_re,Complex.mul_im]
  have hzim : z.im = -2*xi := by simp [z,Complex.mul_re,Complex.mul_im]
  have hwim : w.im = 2*xi := by simp [w,Complex.mul_re,Complex.mul_im]
  have hzn : ‖z‖ = 2*|xi| := by
    simp [z,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hwn : ‖w‖ = 2*|xi| := by
    simp [w,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change z.sqrt + w.sqrt = _
  rw [Complex.sqrt_eq_real_add_ite,Complex.sqrt_eq_real_add_ite,
    hzre,hwre,hzim,hwim,hzn,hwn]
  simp only [add_zero,sub_zero,show (2*|xi|/2 : Real) = |xi| by ring]
  rcases lt_trichotomy xi 0 with h|h|h
  · rw [if_pos (by linarith),if_neg (by linarith : ¬ 0 ≤ 2*xi)]
    push_cast
    ring
  · simp [h]
  · rw [if_neg (by linarith : ¬ 0 ≤ -2*xi),if_pos (by linarith)]
    push_cast
    ring
