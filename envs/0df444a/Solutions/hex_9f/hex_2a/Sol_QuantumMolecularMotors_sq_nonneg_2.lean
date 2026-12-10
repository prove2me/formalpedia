-- Prove2me | solution 2 for QuantumMolecularMotors.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:12:04.180686+00:00
-- url     : https://prove2.me/submissions/6f76ff0e-72a3-4d69-b0dd-0e01e0aa18a0

theorem solution (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg
