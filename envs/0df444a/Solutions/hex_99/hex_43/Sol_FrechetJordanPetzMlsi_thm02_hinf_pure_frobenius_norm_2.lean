-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm02_hinf_pure_frobenius_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:36:30.536021+00:00
-- url     : https://prove2.me/submissions/931f0f6f-b99c-4a06-b055-02b6e98299f6

theorem solution (N : Int) :
    4 * (N * N - 2 * N) + 2 * (N - 1) * (N + 2) * (N + 2) + 4 * N * N
    = 2 * (N * N * N + 7 * N * N - 4 * N - 4) := by
  grind
