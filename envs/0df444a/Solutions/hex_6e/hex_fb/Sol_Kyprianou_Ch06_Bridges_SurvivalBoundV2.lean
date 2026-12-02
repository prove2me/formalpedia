-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.SurvivalBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:08:40.254393+00:00
-- url     : https://prove2.me/submissions/3861910d-9fc4-4c9a-ad9d-87e7f5073a10

import Mathlib.Analysis.SpecialFunctions.Exponential
set_option autoImplicit false

theorem solution (q s : Real) (hq : 0 <= q) (hs : 0 <= s) : Real.exp (-(q * s)) <= 1 := by
  have h : 0 <= q * s := mul_nonneg hq hs
  have h2 : -(q * s) <= 0 := by linarith
  have := Real.exp_le_one_iff.mpr h2
  simpa using this
