-- Prove2me | solution 2 for MimoFirCalibration.qMul_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:58:03.585982+00:00
-- url     : https://prove2.me/submissions/b70854e5-4fd3-4e84-84df-7096cb961e51

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  unfold qEq qMul at *
  simp only [Int.natCast_mul]
  calc a.num * b.num * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm b.num, Int.mul_assoc]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (a.den : Int), Int.mul_assoc]
