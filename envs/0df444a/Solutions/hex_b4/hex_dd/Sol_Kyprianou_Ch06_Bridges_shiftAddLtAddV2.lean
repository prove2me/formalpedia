-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddLtAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:36:47.690768+00:00
-- url     : https://prove2.me/submissions/cfc9ecd2-c1ec-42a6-a9a2-d08dda0185ab

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d : NNReal) (hab : a < b) (hcd : c < d) : a + c < b + d := by
  exact add_lt_add hab hcd
