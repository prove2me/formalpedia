-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeTrans5V2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:04:40.307936+00:00
-- url     : https://prove2.me/submissions/c7f700f1-7434-4149-b0c2-29f0109cde2b

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c d e : NNReal) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) : a ≤ e := by
  exact le_trans hab (le_trans hbc (le_trans hcd hde))
