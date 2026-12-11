-- Prove2me | solution 1 for SchattenCrouzeix.complex_complete_square_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:48:25.273292+00:00
-- url     : https://prove2.me/submissions/2fc6fdd2-7abc-4634-9e6d-cf86ced8d20e

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9
import Theorems.hex_05.hex_8d.Thm_SchattenCrouzeix_int_sq_nonneg

open SchattenCrouzeix

theorem solution (zr zi wr wi : Int) :
    0 ≤ (wr * wr + wi * wi) + 2 * (zr * wr - zi * wi) + (zr * zr + zi * zi) := by
  have h1 : (wr + zr) * (wr + zr) + (wi - zi) * (wi - zi) =
      (wr * wr + wi * wi) + 2 * (zr * wr - zi * wi) + (zr * zr + zi * zi) := by
    have ea : (wr + zr) * (wr + zr) = wr * wr + 2 * (zr * wr) + zr * zr := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c : wr * zr = zr * wr := Int.mul_comm _ _
      omega
    have eb : (wi - zi) * (wi - zi) = wi * wi - 2 * (zi * wi) + zi * zi := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c : wi * zi = zi * wi := Int.mul_comm _ _
      omega
    omega
  rw [← h1]
  have s1 := int_sq_nonneg (wr + zr)
  have s2 := int_sq_nonneg (wi - zi)
  omega
