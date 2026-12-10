-- Prove2me | solution 1 for QuantumImmunology.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:23:01.566829+00:00
-- url     : https://prove2.me/submissions/e965e858-54a0-4315-89cb-9249ac6b9d08

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : x ≤ 0 := by omega
    have h2 : 0 ≤ -x := by omega
    have h3 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h3]
    exact Int.mul_nonneg h2 h2
