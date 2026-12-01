-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopTopNotLeCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:27:43.521845+00:00
-- url     : https://prove2.me/submissions/edd3d791-090f-4da9-88c0-d6809307c309

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s : NNReal) : ¬ ⊤ ≤ (s : WithTop NNReal) := by
  rw [WithTop.top_le_iff]
  exact WithTop.coe_ne_top
