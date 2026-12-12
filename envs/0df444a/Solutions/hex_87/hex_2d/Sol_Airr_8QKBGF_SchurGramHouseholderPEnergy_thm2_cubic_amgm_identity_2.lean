-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_cubic_amgm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:58:38.125857+00:00
-- url     : https://prove2.me/submissions/a2a927c3-8826-455a-9c61-199c8093b08f

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution (X Y : Int) :
    4 * (X + Y) ^ 3 - 27 * X * Y ^ 2 = (2 * X - Y) ^ 2 * (X + 4 * Y) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hL : (X + Y) * (X + Y) = X * X + 2 * (X * Y) + Y * Y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Y X]; omega
  have hL2 : (X + Y) * (X + Y) * (X + Y) =
      X * X * X + 3 * (X * X * Y) + 3 * (X * Y * Y) + Y * Y * Y := by
    rw [hL, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : 2 * (X * Y) * X = 2 * (X * X * Y) := by ac_rfl
    have t2 : 2 * (X * Y) * Y = 2 * (X * Y * Y) := by ac_rfl
    have t3 : Y * Y * X = X * Y * Y := by ac_rfl
    omega
  have hR1 : (2 * X - Y) * (2 * X - Y) = 4 * (X * X) - 4 * (X * Y) + Y * Y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * X * (2 * X) = 4 * (X * X) := by
      have : (2 : Int) * 2 = 4 := rfl; rw [← this]; ac_rfl
    have a2 : 2 * X * Y = 2 * (X * Y) := by ac_rfl
    have a3 : Y * (2 * X) = 2 * (X * Y) := by ac_rfl
    omega
  rw [hL2, hR1]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add]
  have b1 : 4 * (X * X) * X = 4 * (X * X * X) := by ac_rfl
  have b2 : 4 * (X * X) * (4 * Y) = 16 * (X * X * Y) := by
    have : (4 : Int) * 4 = 16 := rfl; rw [← this]; ac_rfl
  have b3 : 4 * (X * Y) * X = 4 * (X * X * Y) := by ac_rfl
  have b4 : 4 * (X * Y) * (4 * Y) = 16 * (X * Y * Y) := by
    have : (4 : Int) * 4 = 16 := rfl; rw [← this]; ac_rfl
  have b5 : Y * Y * X = X * Y * Y := by ac_rfl
  have b6 : Y * Y * (4 * Y) = 4 * (Y * Y * Y) := by ac_rfl
  have c1 : 27 * X * (Y * Y) = 27 * (X * Y * Y) := by ac_rfl
  rw [b1, b2, b3, b4, b5, b6, c1]
  omega
