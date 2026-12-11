-- Prove2me | solution 1 for SchmidtHolonomyMatching.T15_paw_vs_two_plus_inv_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:35:56.635812+00:00
-- url     : https://prove2.me/submissions/999310b6-0741-4591-81fb-01fbafc589c5

theorem solution (d : Int) :
    (d * d - 2 * d + 17) - (d + 1) * (d + 1) = 16 - 4 * d := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega
