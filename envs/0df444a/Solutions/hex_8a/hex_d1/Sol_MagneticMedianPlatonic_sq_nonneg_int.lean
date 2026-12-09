-- Prove2me | solution 1 for MagneticMedianPlatonic.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:59:18.781726+00:00
-- url     : https://prove2.me/submissions/97887836-a758-4586-9117-8544c1fb4632

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at hmul
    exact hmul
