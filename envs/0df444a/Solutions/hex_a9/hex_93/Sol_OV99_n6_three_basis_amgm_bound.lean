-- Prove2me | solution 1 for OV99.n6_three_basis_amgm_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:58:54.805434+00:00
-- url     : https://prove2.me/submissions/d7e4a90d-43fc-4a67-b9aa-3c47b384e336

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_57.hex_cd.Thm_OV99_sq_nonneg

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (x y z d : Int)
    (hx : -d ≤ x ∧ x ≤ d) (hy : -d ≤ y ∧ y ≤ d) (hz : -d ≤ z ∧ z ≤ d) :
    8 * d * (x * x + y * y + z * z) ≤ 11 * d * (x * x + y * y + z * z) - 9 * (x * y * z) := by
  have pair_bound : ∀ a b c : Int, -d ≤ c → c ≤ d → 2 * (a * b * c) ≤ d * (a * a + b * b) := by
    intro a b c hcl hcu
    have hsq1 : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
    have hsq2 : 0 ≤ (a + b) * (a + b) := sq_nonneg (a + b)
    have hab1 : 2 * (a * b) ≤ a * a + b * b := by
      have he : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
      omega
    have hab2 : -(a * a + b * b) ≤ 2 * (a * b) := by
      have he : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
      omega
    have hm3 : 0 ≤ (d + c) * (a * a + b * b - 2 * (a * b)) := Int.mul_nonneg (by omega) (by omega)
    have hm4 : 0 ≤ (d - c) * (a * a + b * b + 2 * (a * b)) := Int.mul_nonneg (by omega) (by omega)
    have hd2 : d * (2 * (a * b)) = 2 * (d * (a * b)) := Int.mul_left_comm d 2 (a * b)
    have hc2ab : c * (2 * (a * b)) = 2 * (a * b * c) := by
      rw [Int.mul_left_comm c 2 (a * b), Int.mul_comm c (a * b)]
    have hexp3 : (d + c) * (a * a + b * b - 2 * (a * b)) =
        d * (a * a + b * b) - 2 * (d * (a * b)) + c * (a * a + b * b) - 2 * (a * b * c) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, hd2, hc2ab]; omega
    have hexp4 : (d - c) * (a * a + b * b + 2 * (a * b)) =
        d * (a * a + b * b) + 2 * (d * (a * b)) - c * (a * a + b * b) - 2 * (a * b * c) := by
      rw [Int.sub_mul, Int.mul_add d (a * a + b * b), Int.mul_add c (a * a + b * b), hd2, hc2ab]; omega
    omega
  have b1 := pair_bound x y z hz.1 hz.2
  have b2 := pair_bound y z x hx.1 hx.2
  have b3 := pair_bound z x y hy.1 hy.2
  have e2 : y * z * x = x * y * z := by rw [Int.mul_comm (y * z) x, Int.mul_assoc x y z]
  have e3 : z * x * y = x * y * z := by rw [Int.mul_assoc z x y, Int.mul_comm z (x * y)]
  rw [e2] at b2; rw [e3] at b3
  have hmul : 2 * d * (x * x + y * y + z * z) =
      d * (x * x + y * y) + d * (y * y + z * z) + d * (z * z + x * x) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_assoc 2 d, Int.mul_assoc 2 d, Int.mul_assoc 2 d]; omega
  have hmul2 : 2 * (d * (x * x + y * y + z * z)) = 2 * d * (x * x + y * y + z * z) :=
    (Int.mul_assoc 2 d _).symm
  have h11 : 11 * d * (x * x + y * y + z * z) = 11 * (d * (x * x + y * y + z * z)) := Int.mul_assoc 11 d _
  have h8 : 8 * d * (x * x + y * y + z * z) = 8 * (d * (x * x + y * y + z * z)) := Int.mul_assoc 8 d _
  omega
