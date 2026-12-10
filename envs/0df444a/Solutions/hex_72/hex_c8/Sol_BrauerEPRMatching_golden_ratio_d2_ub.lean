-- Prove2me | solution 1 for BrauerEPRMatching.golden_ratio_d2_ub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:59:45.047077+00:00
-- url     : https://prove2.me/submissions/7bb68a53-7f74-4389-8b71-39b5083e7bea

import Mathlib.Tactic

theorem solution :
    (0 : Int) < 4 * 8091 * 8091 - 2 * 8091 * 10000 - 10000 * 10000 := by
  norm_num
