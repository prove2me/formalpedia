-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtOfLeOfLeOfLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:00:27.180649+00:00
-- url     : https://prove2.me/submissions/97aaf402-c36f-46c9-bd5f-755a811ec9a7

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c < d) : a < d := by
  exact lt_of_le_of_lt (le_trans hab hbc) hcd
