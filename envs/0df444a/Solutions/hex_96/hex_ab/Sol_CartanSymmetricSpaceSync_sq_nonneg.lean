-- Prove2me | solution 1 for CartanSymmetricSpaceSync.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:35:39.825639+00:00
-- url     : https://prove2.me/submissions/9d51b486-3eb0-4950-a52c-a9d25eddad5a

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := Int.neg_nonneg_of_nonpos hx
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    simpa [Int.neg_mul_neg] using hmul
