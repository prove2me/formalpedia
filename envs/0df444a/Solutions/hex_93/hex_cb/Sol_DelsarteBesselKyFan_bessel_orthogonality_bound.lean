-- Prove2me | solution 1 for DelsarteBesselKyFan.bessel_orthogonality_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:20:32.091454+00:00
-- url     : https://prove2.me/submissions/fa1a2faf-3caf-4c86-a386-02d0cfce8634

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH
import Theorems.hex_e2.hex_42.Thm_DelsarteBesselKyFan_bessel_expansion_identity
import Theorems.hex_26.hex_39.Thm_DelsarteBesselKyFan_bessel_residual_nonneg
import Theorems.hex_a5.hex_a4.Thm_DelsarteBesselKyFan_sq_nonneg_int

open DelsarteBesselKyFan

theorem solution (W : Int) (xs : List (Int × Int))
    (hW : 0 < W) (hC2 : sumC2 xs = W) (hCY : sumCY xs = 0) (hY2 : sumY2 xs ≤ W) :
    sumC xs * sumC xs + sumY xs * sumY xs ≤ W * lenPairs xs := by
  have hexp := bessel_expansion_identity W (sumC xs) (sumY xs) xs
  have hnn := bessel_residual_nonneg W (sumC xs) (sumY xs) xs
  rw [hC2, hCY] at hexp
  have hy_bound : sumY xs * sumY xs * sumY2 xs ≤ sumY xs * sumY xs * W :=
    Int.mul_le_mul_of_nonneg_left hY2 (sq_nonneg_int (sumY xs))
  have a1 : 2 * W * sumC xs * sumC xs = 2 * (W * (sumC xs * sumC xs)) := by
    rw [Int.mul_assoc 2 W (sumC xs), Int.mul_assoc 2 (W * sumC xs) (sumC xs), Int.mul_assoc W (sumC xs) (sumC xs)]
  have a2 : 2 * W * sumY xs * sumY xs = 2 * (W * (sumY xs * sumY xs)) := by
    rw [Int.mul_assoc 2 W (sumY xs), Int.mul_assoc 2 (W * sumY xs) (sumY xs), Int.mul_assoc W (sumY xs) (sumY xs)]
  have a3 : sumC xs * sumC xs * W = W * (sumC xs * sumC xs) := Int.mul_comm _ _
  have a4 : sumY xs * sumY xs * W = W * (sumY xs * sumY xs) := Int.mul_comm _ _
  have a5 : 2 * sumC xs * sumY xs * 0 = 0 := Int.mul_zero _
  have a6 : W * W * lenPairs xs = W * (W * lenPairs xs) := Int.mul_assoc W W (lenPairs xs)
  rw [a1, a2, a3, a5, a6] at hexp
  have hmul : W * (sumC xs * sumC xs + sumY xs * sumY xs) ≤ W * (W * lenPairs xs) := by
    rw [Int.mul_add]
    omega
  by_cases hok : sumC xs * sumC xs + sumY xs * sumY xs ≤ W * lenPairs xs
  · exact hok
  · have hpos : 0 < W * ((sumC xs * sumC xs + sumY xs * sumY xs) - W * lenPairs xs) :=
      Int.mul_pos hW (by omega)
    rw [Int.mul_sub] at hpos
    omega
