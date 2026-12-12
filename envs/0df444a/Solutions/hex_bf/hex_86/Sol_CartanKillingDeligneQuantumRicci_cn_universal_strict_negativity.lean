-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.cn_universal_strict_negativity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:37:05.752833+00:00
-- url     : https://prove2.me/submissions/5c4d36f0-bb50-4282-a168-d22191e0fac9

import Mathlib

theorem solution (n : Int) (hn : n ≥ 2) :
    -(n * n + n - 4) < 0 ∧
    -n * (n + 1) < -(n * n + n - 4) ∧
    n * (n + 1) < (n + 1) * (n + 2) ∧
    -(n * n + n - 4) < (4 * n - 5) * n * (n + 1) ∧
    4 * n - 5 < 8 * n - 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 hn), mul_nonneg (mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 hn)) (sub_nonneg.2 hn)]
