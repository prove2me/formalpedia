-- Prove2me | solution 1 for FiniteFreeOttoVillani.jacobi_bc_parallelogram_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:00:15.144247+00:00
-- url     : https://prove2.me/submissions/4028bdc7-d6cb-4c23-bbc6-145c4fb40d9a

theorem solution (v1 v2 v3 : Int) :
    ((v2 - v1) * (v2 - v1) + (v2 + v1) * (v2 + v1))
      + ((v3 - v1) * (v3 - v1) + (v3 + v1) * (v3 + v1))
      + ((v3 - v2) * (v3 - v2) + (v3 + v2) * (v3 + v2))
      = 4 * (v1 * v1 + v2 * v2 + v3 * v3) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have h1 : v1 * v2 = v2 * v1 := Int.mul_comm v1 v2
  have h2 : v1 * v3 = v3 * v1 := Int.mul_comm v1 v3
  have h3 : v2 * v3 = v3 * v2 := Int.mul_comm v2 v3
  rw [h1, h2, h3]
  omega
