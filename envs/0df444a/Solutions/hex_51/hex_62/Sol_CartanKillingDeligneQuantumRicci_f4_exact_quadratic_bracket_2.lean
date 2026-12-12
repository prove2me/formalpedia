-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.f4_exact_quadratic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:34:09.473862+00:00
-- url     : https://prove2.me/submissions/a2586187-5329-4eb9-814c-9201d76a0dc1

theorem solution :
    let P (p q : Int) := 5355 * p * p - 50022 * p * q + 51692 * q * q
    25011 * 25011 - 5355 * 51692 = 348739461 ∧
    P 11832 10000 > 0 ∧
    P 11833 10000 < 0 ∧
    11833 * 5355 < 25011 * 10000 ∧
    19 * 10000 < 11832 * 24 := by
  decide
