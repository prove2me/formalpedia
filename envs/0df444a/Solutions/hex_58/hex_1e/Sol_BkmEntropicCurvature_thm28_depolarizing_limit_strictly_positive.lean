-- Prove2me | solution 1 for BkmEntropicCurvature.thm28_depolarizing_limit_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:21:37.943855+00:00
-- url     : https://prove2.me/submissions/861fac0c-c663-46ba-87a8-ace067a8fd08

import Mathlib

theorem solution (N : Int) (hN : N >= 2) :
    (N * N + 2 > N * N) /\ (2 * N * N > 0) := by
  constructor <;> nlinarith
