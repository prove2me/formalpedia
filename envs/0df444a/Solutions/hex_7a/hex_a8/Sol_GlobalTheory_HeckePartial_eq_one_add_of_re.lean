-- Prove2me | solution 1 for GlobalTheory.HeckePartial.eq_one_add_of_re
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T12:14:56.934371+00:00
-- url     : https://prove2.me/submissions/37c6f002-9d05-42c1-b90d-6e8ef01a0ed4

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic


set_option autoImplicit false

theorem solution {s : ℂ} (hs : s.re = 1) : s = 1 + (s.im : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [hs, Complex.mul_re]
  · simp [Complex.mul_im]
