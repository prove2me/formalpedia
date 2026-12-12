-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.mul_ge_mul_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:18:51.886301+00:00
-- url     : https://prove2.me/submissions/f72730ef-3943-4b7d-95c9-8358db9304a7

import Mathlib.Tactic.Linarith
theorem solution {a b c d : Int} (hab : a ≥ b) (hcd : c ≥ d)
    (hb : b ≥ 0) (hd : d ≥ 0) : a * c ≥ b * d := by
  nlinarith [mul_nonneg hb (sub_nonneg.2 hcd), mul_nonneg (sub_nonneg.2 hab) (le_trans hd hcd)]
