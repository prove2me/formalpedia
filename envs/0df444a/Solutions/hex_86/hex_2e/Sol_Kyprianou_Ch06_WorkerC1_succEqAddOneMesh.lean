-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.succEqAddOneMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:28:41.471361+00:00
-- url     : https://prove2.me/submissions/1d328742-f224-4e68-94ff-d5e4649a6be8

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : n.succ = n + 1 :=
  Nat.succ_eq_add_one n
