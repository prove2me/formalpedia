-- Prove2me | solution 1 for OV98.sharp_upper_poly_gt_8n9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:56:07.130922+00:00
-- url     : https://prove2.me/submissions/cc2c93c6-0959-47a4-8621-d2e88276abf5

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_5e.hex_ae.Thm_OV98_int_coeff_le_pow
import Theorems.hex_80.hex_15.Thm_OV98_int_pow_step

open OV98

theorem solution (n : Nat) (hn : 26 ≤ n) :
    8 * (n : Int) ^ 9 <
    20 * (n : Int) ^ 9 - 370 * (n : Int) ^ 8 + 1826 * (n : Int) ^ 7 - 4647 * (n : Int) ^ 6 +
    7764 * (n : Int) ^ 5 - 8476 * (n : Int) ^ 4 + 5504 * (n : Int) ^ 3 - 2532 * (n : Int) ^ 2 +
    676 * (n : Int) - 80 := by
  have h1 : (26 : Int) ≤ (n : Int) := by exact_mod_cast hn
  have hn0 : (0 : Int) ≤ (n : Int) := by omega
  let x : Int := (n : Int) - 26
  have hx0 : 0 ≤ x := by omega
  have hcub : 0 < 12 * (n : Int) ^ 3 - 370 * (n : Int) ^ 2 + 1826 * (n : Int) - 4647 := by
    have hnx : (n : Int) = x + 26 := by omega
    rw [hnx]
    have hp2 : (x + 26) ^ 2 = x * x + 52 * x + 676 := by
      rw [Int.pow_succ, Int.pow_one, Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hp3 : (x + 26) ^ 3 = x * (x * x) + 78 * (x * x) + 2028 * x + 17576 := by
      rw [Int.pow_succ, hp2, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      have ha : x * x * x = x * (x * x) := Int.mul_comm (x * x) x
      have hb : 52 * x * x = 52 * (x * x) := Int.mul_assoc 52 x x
      have hc : x * x * 26 = 26 * (x * x) := Int.mul_comm (x * x) 26
      rw [ha, hb, hc]; omega
    rw [hp2, hp3]
    have hm1 : 12 * (x * (x * x) + 78 * (x * x) + 2028 * x + 17576) =
        12 * (x * (x * x)) + 936 * (x * x) + 24336 * x + 210912 := by
      simp only [Int.mul_add, ← Int.mul_assoc]
      have k1 : (12 : Int) * 78 = 936 := rfl
      have k2 : (12 : Int) * 2028 = 24336 := rfl
      have k3 : (12 : Int) * 17576 = 210912 := rfl
      rw [k1, k2, k3]
    have hm2 : 370 * (x * x + 52 * x + 676) = 370 * (x * x) + 19240 * x + 250120 := by
      simp only [Int.mul_add, ← Int.mul_assoc]
      have k1 : (370 : Int) * 52 = 19240 := rfl
      have k2 : (370 : Int) * 676 = 250120 := rfl
      rw [k1, k2]
    rw [hm1, hm2]
    have hx2 : 0 ≤ x * x := Int.mul_nonneg hx0 hx0
    have hx3 : 0 ≤ x * (x * x) := Int.mul_nonneg hx0 hx2
    omega
  have htop : 0 ≤ (12 * (n : Int) ^ 3 - 370 * (n : Int) ^ 2 + 1826 * (n : Int) - 4647) * (n : Int) ^ 6 :=
    Int.mul_nonneg (by omega) (Int.pow_nonneg hn0)
  have htop_exp :
      (12 * (n : Int) ^ 3 - 370 * (n : Int) ^ 2 + 1826 * (n : Int) - 4647) * (n : Int) ^ 6 =
      12 * (n : Int) ^ 9 - 370 * (n : Int) ^ 8 + 1826 * (n : Int) ^ 7 - 4647 * (n : Int) ^ 6 := by
    simp only [Int.sub_mul, Int.add_mul, Int.mul_assoc]
    have p9 : (n : Int) ^ 3 * (n : Int) ^ 6 = (n : Int) ^ 9 := by rw [← Int.pow_add]
    have p8 : (n : Int) ^ 2 * (n : Int) ^ 6 = (n : Int) ^ 8 := by rw [← Int.pow_add]
    have p7 : (n : Int) * (n : Int) ^ 6 = (n : Int) ^ 7 := (int_pow_step (n : Int) 6).symm
    rw [p9, p8, p7]
  rw [htop_exp] at htop
  have h54 : 8476 * (n : Int) ^ 4 ≤ 7764 * (n : Int) ^ 5 :=
    int_coeff_le_pow (n : Int) 8476 7764 4 hn0 (by omega)
  have h32 : 2532 * (n : Int) ^ 2 ≤ 5504 * (n : Int) ^ 3 :=
    int_coeff_le_pow (n : Int) 2532 5504 2 hn0 (by omega)
  omega
