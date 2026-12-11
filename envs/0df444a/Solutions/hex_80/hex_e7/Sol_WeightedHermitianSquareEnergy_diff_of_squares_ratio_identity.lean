-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.diff_of_squares_ratio_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:53:41.996173+00:00
-- url     : https://prove2.me/submissions/07b2850c-bfaa-4c14-8e4e-b4851fd6066e

theorem solution (d s : Int) (hs : s * s = d) :
    2 * d * (s - 1) * (s + 1) = 2 * d * (d - 1) := by
  have h : (s - 1) * (s + 1) = s * s - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  rw [Int.mul_assoc (2 * d) (s - 1) (s + 1), h, hs]
