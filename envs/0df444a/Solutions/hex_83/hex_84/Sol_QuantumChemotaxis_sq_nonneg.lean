-- Prove2me | solution 1 for QuantumChemotaxis.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:57:47.13832+00:00
-- url     : https://prove2.me/submissions/288f8dd4-f482-4142-a56e-da4095af015e

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have eq1 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← eq1]
    exact Int.mul_nonneg h' h'
