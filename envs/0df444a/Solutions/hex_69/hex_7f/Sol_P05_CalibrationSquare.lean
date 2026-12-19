-- Prove2me | solution 1 for P05_CalibrationSquare
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T03:47:43.27125+00:00
-- url     : https://prove2.me/submissions/c3790030-1143-47a3-96ae-f469f87bb168

import Definitions.hex_e8.hex_57.Def_P05_CalibrationSquareModel

namespace P05CalibrationSquare

theorem calibrator (m p q : Int) : signedWeight m p q = m * (p - q) := by
  unfold signedWeight
  rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_comm p m]
  omega

theorem difference (m p q tie : Int) :
    orientedAccept m p q tie p - orientedAccept m p q tie q =
      2 * m * ((p - q) * (p - q)) := by
  have h (a b : Int) :
      a * p + b * (m - p) - (a * q + b * (m - q)) = (a - b) * (p - q) := by
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  unfold orientedAccept
  have hk := h (p * (m - q)) ((m - p) * q)
  have hf : (p * (m - q) - (m - p) * q) * (p - q) = m * ((p - q) * (p - q)) := by
    change signedWeight m p q * (p - q) = _
    rw [calibrator, Int.mul_assoc]
  rw [Int.mul_assoc 2 m ((p - q) * (p - q))]
  simp only [Int.mul_add] at *
  omega

end P05CalibrationSquare

open P05CalibrationSquare

theorem solution : P05CalibrationSquare.Statement :=
  ⟨calibrator, difference⟩
