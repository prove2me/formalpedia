-- Prove2me | solution 1 for BraidLogConcavityCore.burau_m2_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:08:06.114422+00:00
-- url     : https://prove2.me/submissions/61e8b598-4e24-4097-bd4f-1b3e732ffc81

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (x P1 Q1 P2 Q2 : Int) :
    let d := 1 - x
    let C := 1 - x + x * x
    let t11 := 1 - d * (P1 + Q1) + C * P1 * Q1
    let u11 := 1 - d * (P2 + Q2) + C * P2 * Q2
    let tr := t11 * u11 + P1 * (x * Q2) + (x * Q1) * P2 + 1
    let xP := (1 - d * P1) * (1 - d * P2)
    let xQ := (1 - d * Q1) * (1 - d * Q2)
    let P12 := P1 + P2 - d * P1 * P2
    let Q12 := Q1 + Q2 - d * Q1 * Q2
    tr - xP - xQ = C * (P12 * Q12 + x * P1 * Q1 * P2 * Q2) := by
  dsimp only
  have hC : 1 - x + x * x = (1 - x) * (1 - x) + x := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  rw [hC]
  generalize (1 - x) = d
  -- Distribute every product systematically
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  -- Normalize all multiplications by associativity & commutativity using canonical order
  have m1 : P1 * (x * Q2) = x * P1 * Q2 := by ac_rfl
  have m2 : x * Q1 * P2 = x * P2 * Q1 := by ac_rfl
  have m3 : d * P1 * (d * P2) = d * d * P1 * P2 := by ac_rfl
  have m4 : d * Q1 * (d * Q2) = d * d * Q1 * Q2 := by ac_rfl
  have m5 : d * P1 * (d * Q2) = d * d * P1 * Q2 := by ac_rfl
  have m6 : d * Q1 * (d * P2) = d * d * P2 * Q1 := by ac_rfl
  have m7 : d * P1 * (d * d * P2 * Q2) = d * d * d * P1 * P2 * Q2 := by ac_rfl
  have m8 : d * Q1 * (d * d * P2 * Q2) = d * d * d * Q1 * P2 * Q2 := by ac_rfl
  have m9 : d * P1 * (x * P2 * Q2) = d * x * P1 * P2 * Q2 := by ac_rfl
  have m10 : d * Q1 * (x * P2 * Q2) = d * x * Q1 * P2 * Q2 := by ac_rfl
  have m11 : d * d * P1 * Q1 * (d * P2) = d * d * d * P1 * Q1 * P2 := by ac_rfl
  have m12 : d * d * P1 * Q1 * (d * Q2) = d * d * d * P1 * Q1 * Q2 := by ac_rfl
  have m13 : x * P1 * Q1 * (d * P2) = d * x * P1 * Q1 * P2 := by ac_rfl
  have m14 : x * P1 * Q1 * (d * Q2) = d * x * P1 * Q1 * Q2 := by ac_rfl
  have m15 : d * d * P1 * Q1 * (d * d * P2 * Q2) = d * d * d * d * P1 * Q1 * P2 * Q2 := by ac_rfl
  have m16 : d * d * P1 * Q1 * (x * P2 * Q2) = d * d * x * P1 * Q1 * P2 * Q2 := by ac_rfl
  have m17 : x * P1 * Q1 * (d * d * P2 * Q2) = d * d * x * P1 * Q1 * P2 * Q2 := by ac_rfl
  have m18 : x * P1 * Q1 * (x * P2 * Q2) = x * x * P1 * Q1 * P2 * Q2 := by ac_rfl
  have r1 : d * d * (P1 * Q1) = d * d * P1 * Q1 := by ac_rfl
  have r2 : d * d * (P2 * Q1) = d * d * P2 * Q1 := by ac_rfl
  have r3 : d * d * (P1 * Q2) = d * d * P1 * Q2 := by ac_rfl
  have r4 : d * d * (P2 * Q2) = d * d * P2 * Q2 := by ac_rfl
  have r5 : d * d * (d * P1 * P2 * Q1) = d * d * d * P1 * Q1 * P2 := by ac_rfl
  have r6 : d * d * (d * P1 * P2 * Q2) = d * d * d * P1 * P2 * Q2 := by ac_rfl
  have r7 : d * d * (P1 * (d * Q1 * Q2)) = d * d * d * P1 * Q1 * Q2 := by ac_rfl
  have r8 : d * d * (P2 * (d * Q1 * Q2)) = d * d * d * Q1 * P2 * Q2 := by ac_rfl
  have r9 : d * d * (d * P1 * P2 * (d * Q1 * Q2)) = d * d * d * d * P1 * Q1 * P2 * Q2 := by ac_rfl
  have r10 : d * d * (x * P1 * Q1 * P2 * Q2) = d * d * x * P1 * Q1 * P2 * Q2 := by ac_rfl
  have r11 : x * (P1 * Q1) = x * P1 * Q1 := by ac_rfl
  have r12 : x * (P2 * Q1) = x * P2 * Q1 := by ac_rfl
  have r13 : x * (P1 * Q2) = x * P1 * Q2 := by ac_rfl
  have r14 : x * (P2 * Q2) = x * P2 * Q2 := by ac_rfl
  have r15 : x * (d * P1 * P2 * Q1) = d * x * P1 * Q1 * P2 := by ac_rfl
  have r16 : x * (d * P1 * P2 * Q2) = d * x * P1 * P2 * Q2 := by ac_rfl
  have r17 : x * (P1 * (d * Q1 * Q2)) = d * x * P1 * Q1 * Q2 := by ac_rfl
  have r18 : x * (P2 * (d * Q1 * Q2)) = d * x * Q1 * P2 * Q2 := by ac_rfl
  have r19 : x * (d * P1 * P2 * (d * Q1 * Q2)) = d * d * x * P1 * Q1 * P2 * Q2 := by ac_rfl
  have r20 : x * (x * P1 * Q1 * P2 * Q2) = x * x * P1 * Q1 * P2 * Q2 := by ac_rfl
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20]
  omega
