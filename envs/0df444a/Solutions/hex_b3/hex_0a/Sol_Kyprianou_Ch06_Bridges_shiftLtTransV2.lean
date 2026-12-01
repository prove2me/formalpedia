-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtTransV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:33:13.469615+00:00
-- url     : https://prove2.me/submissions/29deed20-101e-4df7-ad19-a2d3fd2d502c

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (hab : a < b) (hbc : b < c) : a < c := by
  exact lt_trans hab hbc
