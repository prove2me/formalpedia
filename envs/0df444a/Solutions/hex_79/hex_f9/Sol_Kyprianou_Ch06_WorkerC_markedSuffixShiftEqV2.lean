-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedSuffixShiftEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:46:27.751698+00:00
-- url     : https://prove2.me/submissions/beb6eec8-edb3-424b-bbce-c7cc33475eed

import Mathlib
set_option autoImplicit false
theorem solution
    (j i : Nat) : j + 1 + i = j + (1 + i) := by
  omega
