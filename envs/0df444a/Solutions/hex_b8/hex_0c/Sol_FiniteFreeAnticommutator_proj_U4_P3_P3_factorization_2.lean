-- Prove2me | solution 2 for FiniteFreeAnticommutator.proj_U4_P3_P3_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:43:15.201271+00:00
-- url     : https://prove2.me/submissions/c4605366-c0f1-4cd2-b261-69dca8652bc0

theorem solution (x : Int) :
    20 * x * x * x * x - 90 * x * x * x + 117 * x * x - 28 * x - 12 =
      (x - 2) * (x - 2) * (20 * x * x - 10 * x - 3) := by
  grind
