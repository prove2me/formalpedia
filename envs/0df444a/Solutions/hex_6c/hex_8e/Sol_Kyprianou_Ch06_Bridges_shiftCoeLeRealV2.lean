-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftCoeLeRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:42:11.755919+00:00
-- url     : https://prove2.me/submissions/7f419d75-cfd4-49cc-b2f9-1105d08b6b6b

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : a ≤ b) : (a : Real) ≤ (b : Real) := by
  exact_mod_cast h
