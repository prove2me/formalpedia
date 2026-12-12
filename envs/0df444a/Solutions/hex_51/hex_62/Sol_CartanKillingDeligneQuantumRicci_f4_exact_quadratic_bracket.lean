-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.f4_exact_quadratic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:31:51.023614+00:00
-- url     : https://prove2.me/submissions/46f3a66a-4fed-477e-a485-c47ab4afdd50

import Mathlib

theorem solution :
    let P (p q : Int) := 5355 * p * p - 50022 * p * q + 51692 * q * q
    25011 * 25011 - 5355 * 51692 = 348739461 ∧
    P 11832 10000 > 0 ∧
    P 11833 10000 < 0 ∧
    11833 * 5355 < 25011 * 10000 ∧
    19 * 10000 < 11832 * 24 := by
  intro P
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num⟩ <;> simp only [P] <;> norm_num
