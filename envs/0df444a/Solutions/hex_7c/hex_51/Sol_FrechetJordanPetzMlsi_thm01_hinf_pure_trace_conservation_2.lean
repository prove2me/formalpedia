-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm01_hinf_pure_trace_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:36:19.227133+00:00
-- url     : https://prove2.me/submissions/7d419990-bd86-4ec0-a4bb-9e5fd84ad20b

theorem solution (N : Int) :
    2 * (N * N - 2 * N) + 2 * (N - 1) * (N + 2) + 2 * N = 4 * (N * N - 1) := by
  grind
