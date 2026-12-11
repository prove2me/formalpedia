-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm01_hinf_pure_trace_conservation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:35:17.93294+00:00
-- url     : https://prove2.me/submissions/5893b04f-6978-4aee-9dfe-e4b5984e02c8

import Mathlib
theorem solution (N : Int) :
    2 * (N * N - 2 * N) + 2 * (N - 1) * (N + 2) + 2 * N = 4 * (N * N - 1) := by ring
