-- Prove2me | solution 1 for KloostermanWignerMagic.holder_vs_weil_denom_diff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:43:09.116537+00:00
-- url     : https://prove2.me/submissions/af338413-8c74-43ec-86ec-123a40002969

import Mathlib.Tactic

theorem solution (p : Int) :
    (4 * p * p * p - 6 * p * p - 6 * p - 2) - 4 * p * (p * p - 2 * p - 1)
    = 2 * (p * p - p - 1) := by
  ring
