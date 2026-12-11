-- Prove2me | solution 2 for QuantumGeneRegulation.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:02:06.846516+00:00
-- url     : https://prove2.me/submissions/1101399e-c71b-41c9-8438-e6ad740e19e9

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have eq1 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← eq1]
    exact Int.mul_nonneg h' h'
