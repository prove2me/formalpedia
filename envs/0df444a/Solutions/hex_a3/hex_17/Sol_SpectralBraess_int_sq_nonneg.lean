-- Prove2me | solution 1 for SpectralBraess.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:04:05.235674+00:00
-- url     : https://prove2.me/submissions/fd60b103-20aa-4de4-921c-e998390ddd2e

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    simpa [Int.neg_mul_neg] using h
