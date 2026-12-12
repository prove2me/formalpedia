-- Prove2me | solution 2 for YM247.sun_sphere_dimension_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:21:54.287681+00:00
-- url     : https://prove2.me/submissions/e25911f6-e664-4702-9ae3-c77b07fdfb2d

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (N : Nat) (hN : N ≥ 2) :
    sumOddFrom3 N = N * N - 1 := by
  match N, hN with
  | 2, _ => rfl
  | k + 3, _ =>
      have ih : sumOddFrom3 (k + 2) = (k + 2) * (k + 2) - 1 :=
        solution (k + 2) (by omega)
      have hstep : sumOddFrom3 (k + 3) = sumOddFrom3 (k + 2) + (2 * (k + 3) - 1) := rfl
      rw [hstep, ih]
      have e1 : (k + 3) * (k + 3) = k * k + 6 * k + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have e2 : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
