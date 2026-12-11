-- Prove2me | solution 1 for FiniteFreeAnticommutator.proj_U4_P3_P3_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:40:42.431364+00:00
-- url     : https://prove2.me/submissions/fdc99249-40dc-498b-8652-88957e077966

import Mathlib.Tactic.Ring

theorem solution (x : Int) :
    20 * x * x * x * x - 90 * x * x * x + 117 * x * x - 28 * x - 12 =
      (x - 2) * (x - 2) * (20 * x * x - 10 * x - 3) := by ring
