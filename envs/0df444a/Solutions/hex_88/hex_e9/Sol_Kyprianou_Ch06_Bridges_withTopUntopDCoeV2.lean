-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopUntopDCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:02:32.605155+00:00
-- url     : https://prove2.me/submissions/c5ff15eb-4ab7-4dec-a25f-dde29b00ea68

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : ((a : WithTop NNReal).untopD 0 = a) := by
  rfl
