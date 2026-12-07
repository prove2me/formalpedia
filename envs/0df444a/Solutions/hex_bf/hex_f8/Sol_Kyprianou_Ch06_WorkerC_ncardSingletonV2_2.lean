-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.ncardSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:02.399483+00:00
-- url     : https://prove2.me/submissions/cc63f009-4675-4ab5-a24b-cf4465e7e79e

import Mathlib.Data.Set.Card
set_option autoImplicit false
theorem solution
    (a : Nat) : Set.ncard ({a} : Set Nat) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
