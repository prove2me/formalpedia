-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:29:24.60959+00:00
-- url     : https://prove2.me/submissions/d97a103e-ccde-4c4e-bf93-c97d71da5810

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s : NNReal) : (s : WithTop NNReal) ≠ ⊤ := by
  exact WithTop.coe_ne_top
