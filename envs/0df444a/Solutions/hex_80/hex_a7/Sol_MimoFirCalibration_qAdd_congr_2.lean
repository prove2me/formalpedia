-- Prove2me | solution 2 for MimoFirCalibration.qAdd_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:57:51.944407+00:00
-- url     : https://prove2.me/submissions/dbde8cd0-3b97-491c-8206-18b04a959107

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  unfold qEq qAdd at *
  simp only [Int.natCast_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b.den : Int), Int.mul_assoc]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.mul_comm (b.den : Int) (b'.den : Int), Int.mul_assoc,
              Int.mul_left_comm (a.den : Int) (b'.den : Int), ← Int.mul_assoc]
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b'.den : Int),
              Int.mul_left_comm (a.den : Int), Int.mul_assoc]
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.mul_comm (a.den : Int) (a'.den : Int), Int.mul_assoc,
              Int.mul_left_comm (b.den : Int) (a'.den : Int), ← Int.mul_assoc,
              Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [Int.add_mul, Int.add_mul, h1, h2]
