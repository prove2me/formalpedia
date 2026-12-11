-- Prove2me | solution 1 for MimoFirCalibration.qMul_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:56:09.109074+00:00
-- url     : https://prove2.me/submissions/9cbcdcff-50a4-4c01-96f9-ecaa70141067

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  unfold qEq at *
  simp only [qMul, Int.natCast_mul]
  calc a.num * b.num * ((a'.den:Int) * (b'.den:Int))
      = (a.num * (a'.den:Int)) * (b.num * (b'.den:Int)) := by
        simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    _ = (a'.num * (a.den:Int)) * (b'.num * (b.den:Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den:Int) * (b.den:Int)) := by
        simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
