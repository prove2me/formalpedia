-- Prove2me | solution 1 for CartanSymmetricSpaceSync.gr_real_so_orbit_dim_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:40:25.537775+00:00
-- url     : https://prove2.me/submissions/76af407a-1c67-4a04-93be-c92ec4849525

theorem solution (r d : Int) :
    2 * (1 + 2 * (d - 2) + (r - 1) * (d - r - 1)) =
    d * (d - 1) - (r - 1) * (r - 2) - (d - r - 1) * (d - r - 2) := by
  have hL : (r - 1) * (d - r - 1) = r * d - r * r - d + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    omega
  have hR1 : d * (d - 1) = d * d - d := by
    rw [Int.mul_sub, Int.mul_one]
  have hR2 : (r - 1) * (r - 2) = r * r - 3 * r + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    omega
  have hR3 : (d - r - 1) * (d - r - 2) = d * d - 2 * (r * d) + r * r - 3 * d + 3 * r + 2 := by
    have hsq : (d - r) * (d - r) = d * d - 2 * (r * d) + r * r := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hrd : d * r = r * d := Int.mul_comm d r
      omega
    have hexp : (d - r - 1) * (d - r - 2) = (d - r) * (d - r) - 3 * (d - r) + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      omega
    rw [hexp, hsq]
    omega
  rw [hL, hR1, hR2, hR3]
  omega
