-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopAddCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:45:07.972561+00:00
-- url     : https://prove2.me/submissions/bd365935-cbf3-4af9-92a4-6558ca42760e

import Mathlib
set_option autoImplicit false

theorem solution
    (a b : NNReal) :
    ((a + b : NNReal) : WithTop NNReal) = (a : WithTop NNReal) + (b : WithTop NNReal) := by
  exact WithTop.coe_add a b
