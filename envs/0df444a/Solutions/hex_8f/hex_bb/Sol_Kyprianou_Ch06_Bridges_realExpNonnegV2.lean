-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.realExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:47:51.912533+00:00
-- url     : https://prove2.me/submissions/5a403d94-c417-41cc-a5c4-c61c9a1f72d2

import Mathlib
set_option autoImplicit false

theorem solution (x : Real) : 0 ≤ Real.exp x := by
  exact (Real.exp_pos x).le
