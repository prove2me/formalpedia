-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalExpZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:53:07.887523+00:00
-- url     : https://prove2.me/submissions/349f6dd4-8ebd-4b53-b3ec-09aad26e8835

import Mathlib
set_option autoImplicit false

theorem solution
    (q : Real) : Real.exp (-q * 0) = 1 := by
  simp
