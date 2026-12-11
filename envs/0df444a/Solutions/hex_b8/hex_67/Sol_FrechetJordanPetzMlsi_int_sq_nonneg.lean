-- Prove2me | solution 1 for FrechetJordanPetzMlsi.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:35:17.108251+00:00
-- url     : https://prove2.me/submissions/ed56d0a9-3be9-4e28-b0fe-2901fa8e1d8a

import Mathlib
theorem solution (x : Int) : 0 <= x * x := by nlinarith [mul_self_nonneg x]
