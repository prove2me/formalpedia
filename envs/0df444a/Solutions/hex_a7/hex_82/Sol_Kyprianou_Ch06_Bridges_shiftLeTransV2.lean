-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeTransV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:16:33.867135+00:00
-- url     : https://prove2.me/submissions/79293059-8b4c-4423-9184-1a9a67e2f1b8

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  exact le_trans hab hbc
