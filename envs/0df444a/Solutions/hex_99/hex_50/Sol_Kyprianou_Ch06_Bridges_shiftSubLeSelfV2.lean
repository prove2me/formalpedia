-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:54:24.221407+00:00
-- url     : https://prove2.me/submissions/ada243a2-4deb-475d-9649-292e8506b53c

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a s : NNReal) : a - s ≤ a := by
  exact tsub_le_self
