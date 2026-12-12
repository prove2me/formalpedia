-- Prove2me | solution 2 for StrongBMVStabilitySharp.l2_stability_amgm_denom
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:51:11.377826+00:00
-- url     : https://prove2.me/submissions/2d3e8314-a38e-4302-8fca-8760593e79e0

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_37.hex_85.Thm_StrongBMVStabilitySharp_sq_nonneg

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (s y p q : Int) (hp : p ≥ 0) (hpq : p ≤ q) :
    (1 + y) * (1 + s * s * y) - (s + 1) * (s + 1) * y = (1 - s * y) * (1 - s * y) ∧
    (1 - s * y) * (1 - s * y) ≥ 0 ∧
    q * q - (p * q + (q - p) * (q - p)) = p * (q - p) ∧
    p * (q - p) ≥ 0 := by
  refine ⟨?_, sq_nonneg _, ?_, Int.mul_nonneg hp (by omega)⟩
  · rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [e1, Int.add_mul, Int.add_mul]
    have a1 : y * (s * s * y) = (s * y) * (s * y) := by
      calc y * (s * s * y) = y * (s * (s * y)) := by rw [Int.mul_assoc s s y]
      _ = s * (y * (s * y)) := Int.mul_left_comm y s (s * y)
      _ = s * (s * (y * y)) := by rw [Int.mul_left_comm y s y]
      _ = (s * y) * (s * y) := by
            calc s * (s * (y * y)) = s * (y * (s * y)) := by rw [Int.mul_left_comm s y y]
            _ = (s * y) * (s * y) := (Int.mul_assoc s y (s * y)).symm
    have a2 : 2 * s * y = 2 * (s * y) := Int.mul_assoc 2 s y
    rw [a1, a2]; omega
  · have sq : (q - p) * (q - p) = q * q - 2 * (p * q) + p * p := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c : q * p = p * q := Int.mul_comm q p
      omega
    rw [sq, Int.mul_sub, Int.mul_comm p q]; omega
