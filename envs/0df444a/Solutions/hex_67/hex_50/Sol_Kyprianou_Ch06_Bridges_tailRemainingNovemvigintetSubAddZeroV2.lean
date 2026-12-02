-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRemainingNovemvigintetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:56:41.563731+00:00
-- url     : https://prove2.me/submissions/33908828-a39e-49e6-bd96-bef8d077ec07

import Mathlib.Data.NNReal.Defs
import Mathlib.Order.WithBot
set_option autoImplicit false

theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p q r s1 t1 u1 v1 : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r - s1 - t1 - u1 - v1 + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p - q - r - s1 - t1 - u1 - v1 := by
  exact add_zero _
