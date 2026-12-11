-- Prove2me | solution 1 for MimoFirCalibration.qAdd_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:56:10.044348+00:00
-- url     : https://prove2.me/submissions/5307c8aa-829e-404e-bf90-f51ad60695d3

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  unfold qEq at *
  simp only [qAdd, Int.natCast_mul]
  calc (a.num * (b.den:Int) + b.num * (a.den:Int)) * ((a'.den:Int) * (b'.den:Int))
      = (a.num * (a'.den:Int)) * ((b.den:Int) * (b'.den:Int)) + (b.num * (b'.den:Int)) * ((a.den:Int) * (a'.den:Int)) := by
        rw [Int.add_mul]
        congr 1 <;> simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    _ = (a'.num * (a.den:Int)) * ((b.den:Int) * (b'.den:Int)) + (b'.num * (b.den:Int)) * ((a.den:Int) * (a'.den:Int)) := by rw [ha, hb]
    _ = (a'.num * (b'.den:Int) + b'.num * (a'.den:Int)) * ((a.den:Int) * (b.den:Int)) := by
        rw [Int.add_mul]
        congr 1 <;> simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
