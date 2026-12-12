-- Prove2me | solution 1 for PermutohedronHallSharp.case_b_superexponential_blowup_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:32:20.047313+00:00
-- url     : https://prove2.me/submissions/66c07f49-90a6-4811-aeef-c1a9cc6300f6

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution
    (s : Nat) (hs : s ≥ 17)
    (lamNum lamDen us us1 : Int)
    (hden : lamDen > 0)
    (hlam : lamNum ≤ lamDen)
    (hus : us ≥ 2 * Int.ofNat s * lamDen)
    (hstep : us1 ≥ (Int.ofNat s + 1) * (us + 2 * lamDen - lamNum * (Int.ofNat s + 1))) :
    2 * us1 ≥ (Int.ofNat s + 1) * us ∧ us1 ≥ 2 * (Int.ofNat s + 1) * lamDen := by
  have hs1 : Int.ofNat s + 1 ≥ 18 := by simp only [Int.ofNat_eq_natCast]; omega
  have h2s : 2 * Int.ofNat s * lamDen = 2 * (Int.ofNat s * lamDen) := Int.mul_assoc 2 (Int.ofNat s) lamDen
  have hlam_mul : lamNum * (Int.ofNat s + 1) ≤ lamDen * (Int.ofNat s + 1) :=
    Int.mul_le_mul_of_nonneg_right hlam (by omega)
  have hmul : lamDen * (Int.ofNat s + 1) = Int.ofNat s * lamDen + lamDen := by
    rw [Int.mul_add, Int.mul_one, Int.mul_comm]
  have hinner : 2 * (us + 2 * lamDen - lamNum * (Int.ofNat s + 1)) ≥ us := by
    omega
  have hinner2 : us + 2 * lamDen - lamNum * (Int.ofNat s + 1) ≥ 2 * lamDen := by
    have hge : Int.ofNat s * lamDen ≥ 17 * lamDen := by
      have h17 : Int.ofNat s ≥ 17 := by simp only [Int.ofNat_eq_natCast]; omega
      exact Int.mul_le_mul_of_nonneg_right h17 (by omega)
    omega
  constructor
  · have h1 := Int.mul_le_mul_of_nonneg_left hinner (show (0 : Int) ≤ Int.ofNat s + 1 by omega)
    have h2 : 2 * us1 ≥ 2 * ((Int.ofNat s + 1) * (us + 2 * lamDen - lamNum * (Int.ofNat s + 1))) :=
      Int.mul_le_mul_of_nonneg_left hstep (by omega)
    have hcomm : 2 * ((Int.ofNat s + 1) * (us + 2 * lamDen - lamNum * (Int.ofNat s + 1))) =
        (Int.ofNat s + 1) * (2 * (us + 2 * lamDen - lamNum * (Int.ofNat s + 1))) := by
      rw [← Int.mul_assoc, Int.mul_comm 2 (Int.ofNat s + 1), Int.mul_assoc]
    omega
  · have h3 := Int.mul_le_mul_of_nonneg_left hinner2 (show (0 : Int) ≤ Int.ofNat s + 1 by omega)
    have hcomm2 : (Int.ofNat s + 1) * (2 * lamDen) = 2 * (Int.ofNat s + 1) * lamDen := by
      rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat s + 1) 2, Int.mul_assoc]
    omega
