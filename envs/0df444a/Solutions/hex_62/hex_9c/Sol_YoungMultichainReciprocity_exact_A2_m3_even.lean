-- Prove2me | solution 1 for YoungMultichainReciprocity.exact_A2_m3_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:50:05.657766+00:00
-- url     : https://prove2.me/submissions/11d0251e-b6e3-4356-a5f8-6b87afc80bd0

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_78.hex_1f.Thm_YoungMultichainReciprocity_twelveC2m3_exact_sum

open YoungMultichainReciprocity

theorem solution (q : Nat) :
    16 * twelveC2m3 (2 * (q : Int)) q =
      (q : Int) * ((2 * (q : Int)) ^ 4 + 18 * (2 * (q : Int)) ^ 3 +
        124 * (2 * (q : Int)) ^ 2 + 216 * (2 * (q : Int)) + 64) := by
  rw [twelveC2m3_exact_sum]
  unfold m3Poly
  generalize (q : Int) = x
  have p2 : (2 * x) ^ 2 = 4 * (x * x) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have : (2 : Int) * 2 = 4 := rfl
    calc (2 * x) * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
      _ = 4 * (x * x) := by rw [this]
  have p3 : (2 * x) ^ 3 = 8 * (x * x * x) := by
    rw [Int.pow_succ, p2]
    have : (4 : Int) * 2 = 8 := rfl
    calc 4 * (x * x) * (2 * x) = (4 * 2) * (x * x * x) := by ac_rfl
      _ = 8 * (x * x * x) := by rw [this]
  have p4 : (2 * x) ^ 4 = 16 * (x * x * x * x) := by
    rw [Int.pow_succ, p3]
    have : (8 : Int) * 2 = 16 := rfl
    calc 8 * (x * x * x) * (2 * x) = (8 * 2) * (x * x * x * x) := by ac_rfl
      _ = 16 * (x * x * x * x) := by rw [this]
  have hL1 : (x * x * x + 6 * x * x + 11 * x) * (2 * x * (2 * x)) =
      4 * (x * x * x * x * x) + 24 * (x * x * x * x) + 44 * (x * x * x) := by
    have h4 : 2 * x * (2 * x) = 4 * (x * x) := by
      have : (2 : Int) * 2 = 4 := rfl
      calc 2 * x * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
        _ = 4 * (x * x) := by rw [this]
    rw [h4, Int.add_mul, Int.add_mul]
    have a1 : x * x * x * (4 * (x * x)) = 4 * (x * x * x * x * x) := by ac_rfl
    have a2 : 6 * x * x * (4 * (x * x)) = 24 * (x * x * x * x) := by
      have : (6 : Int) * 4 = 24 := rfl
      calc 6 * x * x * (4 * (x * x)) = (6 * 4) * (x * x * x * x) := by ac_rfl
        _ = 24 * (x * x * x * x) := by rw [this]
    have a3 : 11 * x * (4 * (x * x)) = 44 * (x * x * x) := by
      have : (11 : Int) * 4 = 44 := rfl
      calc 11 * x * (4 * (x * x)) = (11 * 4) * (x * x * x) := by ac_rfl
        _ = 44 * (x * x * x) := by rw [this]
    rw [a1, a2, a3]
  have hL2 : (2 * x * x * x * x + 9 * x * x * x + 4 * x * x - 21 * x) * (2 * x) =
      4 * (x * x * x * x * x) + 18 * (x * x * x * x) + 8 * (x * x * x) - 42 * (x * x) := by
    rw [Int.sub_mul, Int.add_mul, Int.add_mul]
    have a1 : 2 * x * x * x * x * (2 * x) = 4 * (x * x * x * x * x) := by
      have : (2 : Int) * 2 = 4 := rfl
      calc 2 * x * x * x * x * (2 * x) = (2 * 2) * (x * x * x * x * x) := by ac_rfl
        _ = 4 * (x * x * x * x * x) := by rw [this]
    have a2 : 9 * x * x * x * (2 * x) = 18 * (x * x * x * x) := by
      have : (9 : Int) * 2 = 18 := rfl
      calc 9 * x * x * x * (2 * x) = (9 * 2) * (x * x * x * x) := by ac_rfl
        _ = 18 * (x * x * x * x) := by rw [this]
    have a3 : 4 * x * x * (2 * x) = 8 * (x * x * x) := by
      have : (4 : Int) * 2 = 8 := rfl
      calc 4 * x * x * (2 * x) = (4 * 2) * (x * x * x) := by ac_rfl
        _ = 8 * (x * x * x) := by rw [this]
    have a4 : 21 * x * (2 * x) = 42 * (x * x) := by
      have : (21 : Int) * 2 = 42 := rfl
      calc 21 * x * (2 * x) = (21 * 2) * (x * x) := by ac_rfl
        _ = 42 * (x * x) := by rw [this]
    rw [a1, a2, a3, a4]
  have hR : x * (16 * (x * x * x * x) + 18 * (8 * (x * x * x)) + 124 * (4 * (x * x)) + 216 * (2 * x) + 64) =
      16 * (x * x * x * x * x) + 144 * (x * x * x * x) + 496 * (x * x * x) + 432 * (x * x) + 64 * x := by
    simp only [Int.mul_add]
    have b1 : x * (16 * (x * x * x * x)) = 16 * (x * x * x * x * x) := by ac_rfl
    have b2 : x * (18 * (8 * (x * x * x))) = 144 * (x * x * x * x) := by
      have : (18 : Int) * 8 = 144 := rfl
      calc x * (18 * (8 * (x * x * x))) = (18 * 8) * (x * x * x * x) := by ac_rfl
        _ = 144 * (x * x * x * x) := by rw [this]
    have b3 : x * (124 * (4 * (x * x))) = 496 * (x * x * x) := by
      have : (124 : Int) * 4 = 496 := rfl
      calc x * (124 * (4 * (x * x))) = (124 * 4) * (x * x * x) := by ac_rfl
        _ = 496 * (x * x * x) := by rw [this]
    have b4 : x * (216 * (2 * x)) = 432 * (x * x) := by
      have : (216 : Int) * 2 = 432 := rfl
      calc x * (216 * (2 * x)) = (216 * 2) * (x * x) := by ac_rfl
        _ = 432 * (x * x) := by rw [this]
    have b5 : x * 64 = 64 * x := Int.mul_comm _ _
    rw [b1, b2, b3, b4, b5]
  have c3 : 3 * x * x * x * x = 3 * (x * x * x * x) := by ac_rfl
  have c5 : 5 * x * x * x = 5 * (x * x * x) := by ac_rfl
  have c15 : 15 * x * x = 15 * (x * x) := by ac_rfl
  rw [hL1, hL2, p4, p3, p2, hR, c3, c5, c15]
  omega
