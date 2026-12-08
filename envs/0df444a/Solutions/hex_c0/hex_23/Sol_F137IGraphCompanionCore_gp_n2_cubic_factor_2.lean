-- Prove2me | solution 2 for F137IGraphCompanionCore.gp_n2_cubic_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:10:19.520491+00:00
-- url     : https://prove2.me/submissions/85576216-8e50-4289-ac68-2871027ae148

theorem solution (z : Int) :
    (z - 2) * (z * z - z - 7) = z * (z * z) - 3 * (z * z) - 5 * z + 14 := by
  have h1 : (z - 2) * (z * z - z - 7) = z * (z * z - z - 7) - 2 * (z * z - z - 7) :=
    Int.sub_mul z 2 (z * z - z - 7)
  have h2 : z * (z * z - z - 7) = z * (z * z) - z * z - 7 * z := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_comm z 7]
  have h3 : 2 * (z * z - z - 7) = 2 * (z * z) - 2 * z - 14 := by
    rw [Int.mul_sub, Int.mul_sub]; rfl
  rw [h1, h2, h3]
  omega
