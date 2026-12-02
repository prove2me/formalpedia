-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diffSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:50:55.280681+00:00
-- url     : https://prove2.me/submissions/93e00fa5-e6c2-481e-affe-5fd247a1d860

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S \ S = (∅ : Set α) := by
  simp
