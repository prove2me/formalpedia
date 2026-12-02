-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalENNRealAddV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:16:16.704513+00:00
-- url     : https://prove2.me/submissions/7386867a-9eeb-45d6-af6e-7416eb4c0237

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

theorem solution
    (q s t : Real) (hq : 0 <= q) (hs : 0 <= s) (ht : 0 <= t) : ENNReal.ofReal (Real.exp (-q * (s + t))) = ENNReal.ofReal (Real.exp (-q * s)) * ENNReal.ofReal (Real.exp (-q * t)) := by
  have h : -q * (s + t) = (-q * s) + (-q * t) := by ring
  rw [h, Real.exp_add]
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
