-- Prove2me | solution 1 for Antidistinguishability.qutrit_elliptic_lagrange_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:49:58.344472+00:00
-- url     : https://prove2.me/submissions/6f08c606-6033-489c-9174-02ac97cba8b3

namespace Antidistinguishability

private theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcm : y * x = x * y := by ac_rfl
  omega

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (b c t1 t2 u1 u2 : Int) :
    (b * b * t2 + c * c * t1) * (t1 * (u1 * u1) + t2 * (u2 * u2))
      - t1 * t2 * ((b * u1 + c * u2) * (b * u1 + c * u2))
      = (b * t2 * u2 - c * t1 * u1) * (b * t2 * u2 - c * t1 * u1) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, int_sq_add (b * u1) (c * u2),
      int_sq_sub (b * t2 * u2) (c * t1 * u1), Int.mul_add, Int.mul_add]
  have s1 : b * b * t2 * (t1 * (u1 * u1)) = b * b * t1 * t2 * u1 * u1 := by ac_rfl
  have s2 : t1 * t2 * (b * u1 * (b * u1)) = b * b * t1 * t2 * u1 * u1 := by ac_rfl
  have s3 : c * c * t1 * (t2 * (u2 * u2)) = c * c * t1 * t2 * u2 * u2 := by ac_rfl
  have s4 : t1 * t2 * (c * u2 * (c * u2)) = c * c * t1 * t2 * u2 * u2 := by ac_rfl
  have s5 : b * b * t2 * (t2 * (u2 * u2)) = b * t2 * u2 * (b * t2 * u2) := by ac_rfl
  have s6 : c * c * t1 * (t1 * (u1 * u1)) = c * t1 * u1 * (c * t1 * u1) := by ac_rfl
  have s7 : t1 * t2 * (2 * (b * u1 * (c * u2))) = 2 * (b * t2 * u2 * (c * t1 * u1)) := by ac_rfl
  rw [s1, s2, s3, s4, s5, s6, s7]
  omega
