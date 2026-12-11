-- Prove2me | solution 2 for CoadjointFlagSync.rigidity_linear_coeff_23
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:51:21.677394+00:00
-- url     : https://prove2.me/submissions/e0e277ae-8433-423c-84b6-040ad57aba0f

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_9b.hex_74.Thm_CoadjointFlagSync_rigidity_core_identity

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 w12 w13 : Int) :
    8 * (w12 * D1) * (w13 * (D1 + D2))
      - 4 * (w12 * w12 * D1 * (D1 + D2) + w13 * w13 * (D1 + D2) * D1)
      = -4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13)) := by
  have h := rigidity_core_identity D1 (D1 + D2) w12 w13
  have hcomm : -4 * (D1 + D2) * D1 = -4 * D1 * (D1 + D2) := by
    rw [Int.mul_assoc (-4) (D1 + D2) D1, Int.mul_comm (D1 + D2) D1, ← Int.mul_assoc]
  rw [hcomm] at h
  exact h
