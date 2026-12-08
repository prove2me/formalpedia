-- Prove2me | solution 1 for F137IGraphCompanionCore.phi5_norm_five
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:13:04.400273+00:00
-- url     : https://prove2.me/submissions/c2d0234f-7491-4ab6-9287-04ad58002208

theorem solution (z : Int) :
    (z + 3) * (2 - z) + (z * z + z - 1) = 5 := by
  have h1 : (z + 3) * (2 - z) = 6 - z - z * z := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm z 2]
    omega
  rw [h1]
  omega
