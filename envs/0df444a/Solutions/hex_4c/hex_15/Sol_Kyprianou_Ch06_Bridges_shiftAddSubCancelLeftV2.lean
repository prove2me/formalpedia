-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddSubCancelLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:31:39.2237+00:00
-- url     : https://prove2.me/submissions/638de797-2313-434b-a854-0dfb0229071f

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s t : NNReal) : s + t - s = t := by
  simp [add_comm]
