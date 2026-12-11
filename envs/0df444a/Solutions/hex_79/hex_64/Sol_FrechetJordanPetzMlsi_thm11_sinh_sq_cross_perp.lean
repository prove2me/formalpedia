-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm11_sinh_sq_cross_perp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:36:07.833072+00:00
-- url     : https://prove2.me/submissions/c3c0a486-93e0-4274-ae60-25ff78add680

import Mathlib
theorem solution (N : Int) :
    ((N + 2) - 2) * ((N + 2) - 2) = N * N /\
    4 * (N + 2) * 2 = 8 * (N + 2) := by
  constructor <;> ring
