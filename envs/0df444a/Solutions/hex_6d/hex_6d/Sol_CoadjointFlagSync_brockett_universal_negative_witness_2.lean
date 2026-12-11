-- Prove2me | solution 2 for CoadjointFlagSync.brockett_universal_negative_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:31:11.962648+00:00
-- url     : https://prove2.me/submissions/2cfb6f5e-1e53-43a5-878a-1dddeeb2de0a

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 : Int) (hD1 : 0 < D1) (hD2 : 0 < D2) :
    let p := D2 * (D1 + D2)
    let q := 4 * (D1 * D1)
    2 * (D1 * D1) * p - D2 * (D1 + D2) * q = -2 * (D1 * D1) * (D2 * (D1 + D2))
      ∧ 2 * (D1 * D1) * p - D2 * (D1 + D2) * q < 0 := by
  dsimp only
  have h1 : 2 * (D1 * D1) * (D2 * (D1 + D2)) - D2 * (D1 + D2) * (4 * (D1 * D1))
      = -2 * (D1 * D1) * (D2 * (D1 + D2)) := by
    have a1 : D2 * (D1 + D2) * (4 * (D1 * D1)) = 4 * ((D1 * D1) * (D2 * (D1 + D2))) := by
      rw [← Int.mul_assoc (D2 * (D1 + D2)) 4 (D1 * D1),
          Int.mul_comm (D2 * (D1 + D2)) 4,
          Int.mul_assoc 4 (D2 * (D1 + D2)) (D1 * D1),
          Int.mul_comm (D2 * (D1 + D2)) (D1 * D1)]
    have a2 : 2 * (D1 * D1) * (D2 * (D1 + D2)) = 2 * ((D1 * D1) * (D2 * (D1 + D2))) := by
      rw [Int.mul_assoc]
    have a3 : -2 * (D1 * D1) * (D2 * (D1 + D2)) = -2 * ((D1 * D1) * (D2 * (D1 + D2))) := by
      rw [Int.mul_assoc]
    rw [a1, a2, a3]
    omega
  constructor
  · exact h1
  · rw [h1]
    have hp1 : 0 < D1 * D1 := Int.mul_pos hD1 hD1
    have hp2 : 0 < D2 * (D1 + D2) := Int.mul_pos hD2 (by omega)
    have hprod : 0 < (D1 * D1) * (D2 * (D1 + D2)) := Int.mul_pos hp1 hp2
    have a3 : -2 * (D1 * D1) * (D2 * (D1 + D2)) = -2 * ((D1 * D1) * (D2 * (D1 + D2))) := by
      rw [Int.mul_assoc]
    rw [a3]
    omega
