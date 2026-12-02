-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalExpPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:56:28.614214+00:00
-- url     : https://prove2.me/submissions/f34e8275-5b34-4286-91cd-86e2756cd955

import Mathlib
set_option autoImplicit false

theorem solution
    (q s : Real) : 0 < Real.exp (-q * s) := by
  exact Real.exp_pos _
