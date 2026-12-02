-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageInterEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:56:59.74615+00:00
-- url     : https://prove2.me/submissions/c506dced-28a0-414f-a69e-921179ca21cd

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α -> β) (s t : Set β) (h : s ∩ t = ∅) :
    Set.preimage f s ∩ Set.preimage f t = ∅ := by
  rw [← Set.preimage_inter, h, Set.preimage_empty]
