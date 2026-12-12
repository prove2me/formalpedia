-- Prove2me | solution 1 for FiniteFreeRootGaps.phi_square_identity_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:15:19.926169+00:00
-- url     : https://prove2.me/submissions/62106c9d-6973-4a8b-a7b8-7998fa6d315e

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (p q r s : Int) :
    (p * s - r * q) * (p * s - r * q) =
    ((q - p) * s) * ((q - p) * s) + ((s - r) * q) * ((s - r) * q) -
    2 * (((q - p) * s) * ((s - r) * q)) := by
  have hd : (q - p) * s - (s - r) * q = r * q - p * s := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_comm q s]; omega
  have hsq : ((q - p) * s - (s - r) * q) * ((q - p) * s - (s - r) * q) =
             ((q - p) * s) * ((q - p) * s) + ((s - r) * q) * ((s - r) * q) -
             2 * (((q - p) * s) * ((s - r) * q)) := by
    let X := (q - p) * s; let Y := (s - r) * q
    change (X - Y) * (X - Y) = X * X + Y * Y - 2 * (X * Y)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm Y X]; omega
  rw [← hsq, hd]
  have hneg : r * q - p * s = -(p * s - r * q) := by omega
  rw [hneg, Int.neg_mul_neg]
