-- Prove2me | solution 1 for FiniteFreeOttoVillani.circular_laplacian_identity_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:59:07.591551+00:00
-- url     : https://prove2.me/submissions/80a22fc6-80ec-4717-b4f4-d6a9960e69ae

theorem solution (v1 v2 v3 v4 : Int) :
    (v1 - v2) * (v1 - v2) + (v1 - v3) * (v1 - v3) + (v1 - v4) * (v1 - v4)
      + (v2 - v3) * (v2 - v3) + (v2 - v4) * (v2 - v4) + (v3 - v4) * (v3 - v4)
      = 4 * (v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4)
        - (v1 + v2 + v3 + v4) * (v1 + v2 + v3 + v4) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  have h12 : v2 * v1 = v1 * v2 := Int.mul_comm v2 v1
  have h13 : v3 * v1 = v1 * v3 := Int.mul_comm v3 v1
  have h14 : v4 * v1 = v1 * v4 := Int.mul_comm v4 v1
  have h23 : v3 * v2 = v2 * v3 := Int.mul_comm v3 v2
  have h24 : v4 * v2 = v2 * v4 := Int.mul_comm v4 v2
  have h34 : v4 * v3 = v3 * v4 := Int.mul_comm v4 v3
  rw [h12, h13, h14, h23, h24, h34]
  omega
