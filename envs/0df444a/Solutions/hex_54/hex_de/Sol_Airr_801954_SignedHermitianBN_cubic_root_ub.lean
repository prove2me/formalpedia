-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.cubic_root_ub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:07:06.853667+00:00
-- url     : https://prove2.me/submissions/4812d911-f682-48f1-a345-01a437c0c4c1

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    0 < 100 * (524480 : Int) ^ 3 - 36 * 524480 ^ 2 * 1000000 -
      524480 * 1000000 ^ 2 - 4 * 1000000 ^ 3 := by norm_num
