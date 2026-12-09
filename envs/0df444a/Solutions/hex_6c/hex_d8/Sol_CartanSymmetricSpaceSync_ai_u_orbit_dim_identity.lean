-- Prove2me | solution 1 for CartanSymmetricSpaceSync.ai_u_orbit_dim_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:41:14.966685+00:00
-- url     : https://prove2.me/submissions/b452e304-b238-4cc5-9554-b9cfbf496bd6

theorem solution (d : Int) :
    2 * (d * d) - (d - 1) * (d - 2) = d * d + 3 * d - 2 := by
  have h : (d - 1) * (d - 2) = d * d - 3 * d + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    omega
  omega
