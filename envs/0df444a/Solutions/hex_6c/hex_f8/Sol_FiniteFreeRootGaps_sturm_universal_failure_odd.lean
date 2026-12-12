-- Prove2me | solution 1 for FiniteFreeRootGaps.sturm_universal_failure_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:15:52.050731+00:00
-- url     : https://prove2.me/submissions/f9c80bdc-5c26-4dcf-ba98-698992c488bb

import Mathlib
theorem solution (d : Nat) (hd : 5 ≤ d) :
    80000 * d * (2 * d + 1) < 98596 * 2 * (d * d - 1) := by
  have h : d * d ≥ 5 * d := Nat.mul_le_mul_right d hd
  have : d * d - 1 + 1 = d * d := Nat.sub_add_cancel (by nlinarith)
  nlinarith
