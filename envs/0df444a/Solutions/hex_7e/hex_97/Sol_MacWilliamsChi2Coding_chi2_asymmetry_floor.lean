-- Prove2me | solution 1 for MacWilliamsChi2Coding.chi2_asymmetry_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:36:53.285809+00:00
-- url     : https://prove2.me/submissions/60e2160c-6945-4403-8309-644b485ba416

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (q n k D XC XCp : Nat)
    (hq : 2 ≤ q) (hC : D ≤ XC) (hCp : D ≤ XCp)
    (hratio : XC * q ^ (2 * k) = XCp * q ^ n) :
    (n ≥ 2 * k → D * q ^ (n - 2 * k) ≤ XC) ∧
    (2 * k ≥ n → D * q ^ (2 * k - n) ≤ XCp) := by
  constructor
  · intro hge
    have hsplit : q ^ n = q ^ (2 * k) * q ^ (n - 2 * k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    rw [hsplit] at hratio
    have hre : XCp * (q ^ (2 * k) * q ^ (n - 2 * k)) = (XCp * q ^ (n - 2 * k)) * q ^ (2 * k) := by
      rw [Nat.mul_comm (q ^ (2 * k)) (q ^ (n - 2 * k)), ← Nat.mul_assoc]
    have hqpos : 0 < q ^ (2 * k) := Nat.pow_pos (by omega)
    have hXC : XC = XCp * q ^ (n - 2 * k) := Nat.eq_of_mul_eq_mul_right hqpos (by rw [hratio, hre])
    rw [hXC]
    exact Nat.mul_le_mul_right _ hCp
  · intro hge
    have hsplit : q ^ (2 * k) = q ^ n * q ^ (2 * k - n) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    rw [hsplit] at hratio
    have hre : XC * (q ^ n * q ^ (2 * k - n)) = (XC * q ^ (2 * k - n)) * q ^ n := by
      rw [Nat.mul_comm (q ^ n) (q ^ (2 * k - n)), ← Nat.mul_assoc]
    have hqpos : 0 < q ^ n := Nat.pow_pos (by omega)
    have hXCp : XCp = XC * q ^ (2 * k - n) := Nat.eq_of_mul_eq_mul_right hqpos (by rw [← hratio, hre])
    rw [hXCp]
    exact Nat.mul_le_mul_right _ hC
