-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.ncardLeOfSubsetFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:03:47.188314+00:00
-- url     : https://prove2.me/submissions/bf7294bc-1c4a-4962-9aba-bbd73725c9a2

import Mathlib
set_option autoImplicit false
theorem solution (A B : Set Nat) (hAB : A ⊆ B) (hB : B.Finite) : A.ncard ≤ B.ncard :=
  Set.ncard_le_ncard hAB hB
