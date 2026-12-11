-- Prove2me | solution 1 for RechtReComplete45.sylvester_2x2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T21:02:19.906994+00:00
-- url     : https://prove2.me/submissions/5799e28e-b58d-45b2-89f8-877e0ae5e9cc

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open RechtReComplete45

theorem solution (a b c x y : Int) (ha : a > 0) (hdet : a * c - b * b > 0) :
    a * x * x + 2 * b * x * y + c * y * y ≥ 0 := by
  have h : a * (a * x * x + 2 * b * x * y + c * y * y) = (a * x + b * y) ^ 2 + (a * c - b * b) * y ^ 2 := by ring
  by_contra hn
  push_neg at hn
  nlinarith [sq_nonneg (a * x + b * y), mul_nonneg hdet.le (sq_nonneg y), mul_pos ha (neg_pos.mpr hn)]
