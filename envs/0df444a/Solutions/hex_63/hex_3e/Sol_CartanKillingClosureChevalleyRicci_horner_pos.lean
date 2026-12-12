-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.horner_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:03:36.087609+00:00
-- url     : https://prove2.me/submissions/c52f1497-3064-4e03-b63c-58867e363a75

import Mathlib.Tactic.Linarith
theorem solution {m a b : Int} (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) :
    0 < a * m + b := by
  linarith [mul_nonneg ha.le hm]
