-- Prove2me | solution 2 for SchmidtHolonomyMatching.T28_dc5_cubic_slope_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:38:51.411418+00:00
-- url     : https://prove2.me/submissions/92a222ea-a1ac-4048-b416-4ed11359b757

theorem solution (d : Int) :
    d * (d * d - 3 * d + 3) - 4 * ((d - 1) * (d - 1))
    = d * d * d - 7 * (d * d) + 11 * d - 4 := by
  simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_assoc]
  have h1 : d * (3 * d) = 3 * (d * d) := Int.mul_left_comm d 3 d
  have h2 : d * 3 = 3 * d := Int.mul_comm d 3
  rw [h1, h2]
  omega
