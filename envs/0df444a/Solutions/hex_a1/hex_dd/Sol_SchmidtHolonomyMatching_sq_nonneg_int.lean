-- Prove2me | solution 1 for SchmidtHolonomyMatching.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:33:53.952916+00:00
-- url     : https://prove2.me/submissions/e2190432-5031-4c41-a428-a39b3975a94f

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h
    exact h
