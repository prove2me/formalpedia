-- Prove2me | solution 2 for HadamardRenyiCore.rational_weight_denom_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:04:54.96332+00:00
-- url     : https://prove2.me/submissions/1f8bf303-d869-493f-99dc-fa983d9ff828

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_1a.hex_75.Thm_HadamardRenyiCore_expand_sq_sub
import Theorems.hex_40.hex_a9.Thm_HadamardRenyiCore_mul_swap_mid
import Theorems.hex_0f.hex_fb.Thm_HadamardRenyiCore_sq_mul_sq
import Theorems.hex_73.hex_10.Thm_HadamardRenyiCore_sq_nonneg

open HadamardRenyiCore

theorem solution (a q t D : Int) (_hq : 0 < q) (hD : 0 < D)
    (ha : a * a < 8 * (q * q)) :
    0 < 8 * ((q * q) * (D * D)) - 8 * ((a * D) * (q * t)) + 16 * ((q * q) * (t * t)) := by
  have hsq : (4 * (q * t) - a * D) * (4 * (q * t) - a * D) =
      16 * ((q * q) * (t * t)) - 8 * ((a * D) * (q * t)) + (a * a) * (D * D) := by
    rw [expand_sq_sub (4 * (q * t)) (a * D)]
    have c1 : (4 * (q * t)) * (4 * (q * t)) = 16 * ((q * q) * (t * t)) := by
      calc (4 * (q * t)) * (4 * (q * t))
          = (4 * 4) * ((q * t) * (q * t)) := mul_swap_mid 4 (q * t) 4 (q * t)
        _ = 16 * ((q * q) * (t * t)) := by rw [← sq_mul_sq q t]; rfl
    have c2 : 2 * (4 * (q * t) * (a * D)) = 8 * ((a * D) * (q * t)) := by
      rw [Int.mul_assoc 4 (q * t) (a * D), ← Int.mul_assoc 2 4 _, Int.mul_comm (q * t) (a * D)]
      rfl
    have c3 : (a * D) * (a * D) = (a * a) * (D * D) := (sq_mul_sq a D).symm
    rw [c1, c2, c3]
  have h1 : 0 ≤ (4 * (q * t) - a * D) * (4 * (q * t) - a * D) := sq_nonneg _
  have h2 : 0 < (8 * (q * q) - a * a) * (D * D) :=
    Int.mul_pos (by omega) (Int.mul_pos hD hD)
  rw [Int.sub_mul, Int.mul_assoc 8 (q * q) (D * D)] at h2
  omega
