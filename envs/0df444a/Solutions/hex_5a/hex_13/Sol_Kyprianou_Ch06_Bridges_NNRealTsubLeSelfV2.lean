-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealTsubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:56:08.832948+00:00
-- url     : https://prove2.me/submissions/19e59758-d904-4c8a-bc55-3b2f5325cdef

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a s : NNReal) : a - s ≤ a := by
  exact tsub_le_self
