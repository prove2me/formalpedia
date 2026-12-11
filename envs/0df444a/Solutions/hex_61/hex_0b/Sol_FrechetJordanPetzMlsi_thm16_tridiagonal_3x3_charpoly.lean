-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm16_tridiagonal_3x3_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:36:05.44519+00:00
-- url     : https://prove2.me/submissions/43c51e8c-9151-40be-aae9-a0b2c13133f9

import Mathlib
theorem solution (lam b1 b2 : Int) :
    lam * (lam * lam - b2 * b2) - b1 * (b1 * lam) = lam * (lam * lam - (b1 * b1 + b2 * b2)) := by ring
