-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.succEqAddOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:43:09.838173+00:00
-- url     : https://prove2.me/submissions/ecb65c3e-308e-4233-9cfe-d1b89635af59

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : Nat.succ n = n + 1 :=
  rfl
