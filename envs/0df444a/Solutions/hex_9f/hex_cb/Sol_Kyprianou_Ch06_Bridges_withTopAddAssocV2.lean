-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopAddAssocV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:54:35.887331+00:00
-- url     : https://prove2.me/submissions/9e4bbc9e-bbfd-433e-a866-ebc8aa9fed93

import Mathlib
set_option autoImplicit false

theorem solution (a b c : WithTop NNReal) : a + b + c = a + (b + c) := by
  exact add_assoc a b c
