-- Prove2me | solution 1 for CartanSymmetricSpaceSync.plucker_six_class_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:40:14.286177+00:00
-- url     : https://prove2.me/submissions/ab7c906e-e22c-4bc4-bfba-139c6c001d1c

theorem solution (r d : Int) :
    1 + (r - 1) * (d - r - 1) = r * (d - r) - d + 2 := by
  have h1 : (r - 1) * (d - r - 1) = r * d - r * r - d + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    omega
  have h2 : r * (d - r) = r * d - r * r := by
    rw [Int.mul_sub]
  omega
