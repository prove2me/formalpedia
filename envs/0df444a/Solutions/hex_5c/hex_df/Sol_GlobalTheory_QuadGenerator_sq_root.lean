-- Prove2me | solution 1 for GlobalTheory.QuadGenerator.sq_root
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:34:27.395527+00:00
-- url     : https://prove2.me/submissions/c90a4fdc-5a06-4c59-b29e-6b7609929dd6

import Mathlib

theorem solution (d : ℕ) : (Complex.I * (Real.sqrt d : ℝ)) ^ 2 = -(d : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  simp
