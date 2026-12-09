-- Prove2me | solution 1 for F139HammingRookBoxSNF.cartesian_2d_nullity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:38:32.624996+00:00
-- url     : https://prove2.me/submissions/797821b8-e993-4b91-8f36-f6071e6febed

theorem solution (n1 n2 : Int) :
    (1 + (n1 - 1) + (n2 - 1)) + (n1 - 1) * (n2 - 1) = n1 * n2 := by
  have h1 : (n1 - 1) * (n2 - 1) = n1 * n2 - n1 - n2 + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  omega
