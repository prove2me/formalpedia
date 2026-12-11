-- Prove2me | solution 1 for QuantumThermomajorization.classical_4block_zero_marginal_doubling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:31:04.675209+00:00
-- url     : https://prove2.me/submissions/c6ff6173-17ef-47a4-a1f9-f14b34a0dbce

theorem solution (delta a b c d : Int)
    (hdelta : 0 < delta)
    (h1 : a ≤ -delta)
    (hrow : a + b = 0)
    (hcol : a + c = 0)
    (hcomp : a + b + c + d = 0) :
    delta ≤ -a ∧
    delta ≤ b ∧
    delta ≤ c ∧
    delta ≤ -d ∧
    4 * delta ≤ (-a) + b + c + (-d) ∧
    0 < (-a) + b + c + (-d) := by
  omega
