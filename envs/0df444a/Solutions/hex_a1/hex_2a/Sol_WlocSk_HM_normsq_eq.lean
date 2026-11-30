-- Prove2me | solution 1 for WlocSk.HM.normsq_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T12:17:33.610451+00:00
-- url     : https://prove2.me/submissions/6a3aedf7-f2e5-41d4-bddb-e180aca18dc4

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Norm


set_option autoImplicit false

theorem solution (x : ℂ) : star x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, mul_comm]
  exact Complex.mul_conj x
