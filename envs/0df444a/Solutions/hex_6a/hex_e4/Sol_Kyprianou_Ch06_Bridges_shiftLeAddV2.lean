-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:04:13.930671+00:00
-- url     : https://prove2.me/submissions/82de7797-0b0a-4c51-8bd9-c979eab44e79

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s t : NNReal) : s ≤ s + t := by
  exact le_add_right (le_refl s)
