-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.WithTopAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T15:01:09.639224+00:00
-- url     : https://prove2.me/submissions/cbb56d70-d1eb-47a2-b721-6e64c741ae8f

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution
    (a : WithTop NNReal) : a + 0 = a := by
  simp
