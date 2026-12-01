-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.unionEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:06:39.229582+00:00
-- url     : https://prove2.me/submissions/998a351d-326a-4c5f-aa09-5b7f679ea6d0

import Mathlib
set_option autoImplicit false
theorem solution
    {alpha : Type} (s : Set alpha) : s ∪ ∅ = s := by
  exact Set.union_empty s
