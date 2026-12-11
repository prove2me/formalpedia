-- Prove2me | solution 1 for OV96.k3_effective_resistance_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:18:30.373698+00:00
-- url     : https://prove2.me/submissions/4e706eed-1187-4516-8087-5b46e6d44e13

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic
open OV96

theorem solution (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (3 * (a * a * (b + c) + b * b * (c + a) + c * c * (a + b))
      - 2 * (a + b + c) * (a * b + b * c + c * a) =
      c * ((a - b) * (a - b)) + a * ((b - c) * (b - c)) + b * ((c - a) * (c - a))) ∧
    (0 ≤ 3 * (a * a * (b + c) + b * b * (c + a) + c * c * (a + b))
      - 2 * (a + b + c) * (a * b + b * c + c * a)) := by
  have e : 3 * (a * a * (b + c) + b * b * (c + a) + c * c * (a + b))
      - 2 * (a + b + c) * (a * b + b * c + c * a) =
      c * ((a - b) * (a - b)) + a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) := by ring
  refine ⟨e, ?_⟩
  rw [e]
  have := mul_nonneg hc (mul_self_nonneg (a - b))
  have := mul_nonneg ha (mul_self_nonneg (b - c))
  have := mul_nonneg hb (mul_self_nonneg (c - a))
  linarith
