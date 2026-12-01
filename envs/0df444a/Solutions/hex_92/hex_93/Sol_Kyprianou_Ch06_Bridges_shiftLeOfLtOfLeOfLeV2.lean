-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeOfLtOfLeOfLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:00:36.636377+00:00
-- url     : https://prove2.me/submissions/bb608b1b-adae-487d-b97e-c2e01e36cf22

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a < b) (hbc : b ≤ c) (hcd : c ≤ d) : a ≤ d := by
  exact le_trans (le_of_lt hab) (le_trans hbc hcd)
