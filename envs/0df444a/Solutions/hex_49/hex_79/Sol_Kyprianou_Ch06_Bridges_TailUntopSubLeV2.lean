-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailUntopSubLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:23:54.219202+00:00
-- url     : https://prove2.me/submissions/f95d7cd3-69d5-43bd-b2e9-ef57b9e9710b

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - s ≤ l.untopD 0 := by
  exact tsub_le_self
