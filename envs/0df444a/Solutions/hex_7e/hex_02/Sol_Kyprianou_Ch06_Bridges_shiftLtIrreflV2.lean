-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtIrreflV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:19:12.45029+00:00
-- url     : https://prove2.me/submissions/d92c6360-3c89-4534-84d4-0062858d581b

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s : NNReal) : ¬ s < s := by
  exact lt_irrefl s
