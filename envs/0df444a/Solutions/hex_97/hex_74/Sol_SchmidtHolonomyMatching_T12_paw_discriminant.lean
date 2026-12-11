-- Prove2me | solution 1 for SchmidtHolonomyMatching.T12_paw_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:35:06.809527+00:00
-- url     : https://prove2.me/submissions/bdc810e2-47e9-44c4-a1e6-1853a1c8df91

theorem solution (d : Int) :
    (3 * d + 1) * (3 * d + 1) - 4 * (2 * d * d + 2 * d - 4)
    = d * d - 2 * d + 17 := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : d * (3 * d) = 3 * (d * d) := by rw [Int.mul_left_comm]
  rw [h1]
  omega
