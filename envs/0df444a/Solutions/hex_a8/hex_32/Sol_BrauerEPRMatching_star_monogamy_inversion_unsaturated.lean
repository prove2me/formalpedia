-- Prove2me | solution 1 for BrauerEPRMatching.star_monogamy_inversion_unsaturated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:59:42.139563+00:00
-- url     : https://prove2.me/submissions/ec65b7d0-4e76-4d78-9b35-98e49ad80a15

import Mathlib.Tactic

theorem solution (d k : Int) (hd : 3 ≤ d) (hk : 2 ≤ k) :
    k + d - 1 < d * k := by
  nlinarith [mul_pos (show (0:Int) < d - 1 by omega) (show (0:Int) < k - 1 by omega)]
