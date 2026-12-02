-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ExpNegLeOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:07:38.180651+00:00
-- url     : https://prove2.me/submissions/aa6e0434-79e6-4510-a845-901da0d6e65a

import Mathlib.Analysis.SpecialFunctions.Exponential
set_option autoImplicit false

theorem solution (x : Real) (hx : 0 <= x) : Real.exp (-x) <= 1 := by
  have h : -x <= 0 := by linarith
  have := Real.exp_le_one_iff.mpr h
  simpa using this
