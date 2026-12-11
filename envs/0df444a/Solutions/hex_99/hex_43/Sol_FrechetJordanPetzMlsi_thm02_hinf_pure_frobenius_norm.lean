-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm02_hinf_pure_frobenius_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:35:18.78122+00:00
-- url     : https://prove2.me/submissions/3d63bda4-9abf-497b-a5ae-6ad0dbde334a

import Mathlib
theorem solution (N : Int) :
    4 * (N * N - 2 * N) + 2 * (N - 1) * (N + 2) * (N + 2) + 4 * N * N
    = 2 * (N * N * N + 7 * N * N - 4 * N - 4) := by ring
