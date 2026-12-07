-- Prove2me | solution 1 for Antidistinguishability.heron_spectral_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:50:41.356976+00:00
-- url     : https://prove2.me/submissions/7b6ec46e-339c-4274-a582-794006a97e5b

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
theorem solution (x0 x1 x2 : Int) :
    2 * (x0 * x0 * x0 * x0 + x1 * x1 * x1 * x1 + x2 * x2 * x2 * x2)
      - (x0 * x0 + x1 * x1 + x2 * x2) * (x0 * x0 + x1 * x1 + x2 * x2)
      = (x0 + x1 + x2) * (x0 + x1 - x2) * (x0 - x1 + x2) * (x0 - x1 - x2) := by
  rw [int_sq_add (x0 * x0 + x1 * x1) (x2 * x2), int_sq_add (x0 * x0) (x1 * x1)]
  have h1 : (x0 * x0) * (x0 * x0) = x0 * x0 * x0 * x0 := by ac_rfl
  have h2 : (x1 * x1) * (x1 * x1) = x1 * x1 * x1 * x1 := by ac_rfl
  have h3 : (x2 * x2) * (x2 * x2) = x2 * x2 * x2 * x2 := by ac_rfl
  have h4 : (x0 * x0 + x1 * x1) * (x2 * x2) = (x0 * x0) * (x2 * x2) + (x1 * x1) * (x2 * x2) :=
    Int.add_mul _ _ _
  rw [h1, h2, h3, h4]
  have hA : (x0 + x1 + x2) * (x0 + x1 - x2) = (x0 * x0 + x1 * x1 - x2 * x2) + 2 * (x0 * x1) := by
    rw [Int.add_mul, Int.mul_sub]
    have r1 : (x0 + x1) * (x0 + x1) = x0 * x0 + 2 * (x0 * x1) + x1 * x1 := int_sq_add x0 x1
    have r2 : x2 * (x0 + x1 - x2) = x2 * x0 + x2 * x1 - x2 * x2 := by
      rw [Int.mul_sub, Int.mul_add]
    have r3 : (x0 + x1) * x2 = x0 * x2 + x1 * x2 := Int.add_mul _ _ _
    have c1 : x2 * x0 = x0 * x2 := by ac_rfl
    have c2 : x2 * x1 = x1 * x2 := by ac_rfl
    rw [Int.mul_add] at *; rw [r1, r2, r3, c1, c2]; omega
  have hB : (x0 - x1 + x2) * (x0 - x1 - x2) = (x0 * x0 + x1 * x1 - x2 * x2) - 2 * (x0 * x1) := by
    rw [Int.add_mul (x0 - x1) x2, Int.mul_sub (x0 - x1) (x0 - x1) x2,
        Int.mul_sub x2 (x0 - x1) x2, int_sq_sub x0 x1,
        Int.sub_mul x0 x1 x2, Int.mul_sub x2 x0 x1]
    have c1 : x2 * x0 = x0 * x2 := by ac_rfl
    have c2 : x2 * x1 = x1 * x2 := by ac_rfl
    rw [c1, c2]; omega
  have eqAll : ((x0 + x1 + x2) * (x0 + x1 - x2)) * ((x0 - x1 + x2) * (x0 - x1 - x2))
      = x0 * x0 * x0 * x0 + x1 * x1 * x1 * x1 + x2 * x2 * x2 * x2
        - 2 * ((x0 * x0) * (x1 * x1)) - 2 * ((x0 * x0) * (x2 * x2)) - 2 * ((x1 * x1) * (x2 * x2)) := by
    rw [hA, hB]
    have diff_sq (U V : Int) : (U + V) * (U - V) = U * U - V * V := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have : V * U = U * V := by ac_rfl
      omega
    rw [diff_sq]
    rw [int_sq_sub (x0 * x0 + x1 * x1) (x2 * x2), int_sq_add (x0 * x0) (x1 * x1)]
    have u4 : (x0 * x0 + x1 * x1) * (x2 * x2) = (x0 * x0) * (x2 * x2) + (x1 * x1) * (x2 * x2) :=
      Int.add_mul _ _ _
    have v2 : (2 * (x0 * x1)) * (2 * (x0 * x1)) = 4 * ((x0 * x0) * (x1 * x1)) := by
      calc (2 * (x0 * x1)) * (2 * (x0 * x1)) = (2 * 2) * ((x0 * x0) * (x1 * x1)) := by ac_rfl
        _ = 4 * ((x0 * x0) * (x1 * x1)) := rfl
    rw [h1, h2, h3, u4, v2]
    omega
  have rassoc : (x0 + x1 + x2) * (x0 + x1 - x2) * (x0 - x1 + x2) * (x0 - x1 - x2)
      = ((x0 + x1 + x2) * (x0 + x1 - x2)) * ((x0 - x1 + x2) * (x0 - x1 - x2)) := by ac_rfl
  rw [rassoc, eqAll]
  omega
