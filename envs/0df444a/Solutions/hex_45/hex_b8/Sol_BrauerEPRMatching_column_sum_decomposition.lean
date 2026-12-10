-- Prove2me | solution 1 for BrauerEPRMatching.column_sum_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:50:00.273509+00:00
-- url     : https://prove2.me/submissions/fb4ebcdd-f322-4134-909a-60e8a5d784f8

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (d w_M w_F : Int) :
    d * w_M + (w_F - w_M) = w_F + (d - 1) * w_M := by ring
