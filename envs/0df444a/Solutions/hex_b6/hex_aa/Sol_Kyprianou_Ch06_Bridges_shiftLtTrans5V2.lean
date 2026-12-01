-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtTrans5V2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:04:48.53112+00:00
-- url     : https://prove2.me/submissions/586679cd-ab15-4d38-b20a-e7ea6c2fd0f4

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d e : NNReal) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) : a < e := by
  exact lt_trans hab (lt_trans hbc (lt_trans hcd hde))
