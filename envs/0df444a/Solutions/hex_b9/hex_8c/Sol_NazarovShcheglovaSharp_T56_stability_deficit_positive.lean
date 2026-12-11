-- Prove2me | solution 1 for NazarovShcheglovaSharp.T56_stability_deficit_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:31:30.698693+00:00
-- url     : https://prove2.me/submissions/6ae39991-3016-4121-8215-0f98b9441142

import Mathlib

theorem solution (N D I : Nat) (hth : N < D) (hI : 0 < I) :
    0 < (D - N) * I := by
  exact Nat.mul_pos (by omega) hI
