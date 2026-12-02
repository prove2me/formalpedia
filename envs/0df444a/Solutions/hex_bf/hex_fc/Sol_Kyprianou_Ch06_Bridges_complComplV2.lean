-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.complComplV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:58:17.626152+00:00
-- url     : https://prove2.me/submissions/042e863e-c613-471f-8958-711ba24a3995

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : Set.compl (Set.compl S) = S := by
  exact compl_compl S
