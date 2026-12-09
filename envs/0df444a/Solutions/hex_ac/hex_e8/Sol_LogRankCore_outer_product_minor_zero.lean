-- Prove2me | solution 1 for LogRankCore.outer_product_minor_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:11:19.564967+00:00
-- url     : https://prove2.me/submissions/5690d2c8-998a-43a2-8e43-162d93e6925b

import Definitions.hex_ed.hex_ff.Def_LogRankCore_95WSCZ

open LogRankCore

theorem solution {X Y : Type} (u : X → Int) (v : Y → Int)
    (x1 x2 : X) (y1 y2 : Y) :
    (u x1 * v y1) * (u x2 * v y2) - (u x1 * v y2) * (u x2 * v y1) = 0 := by
  have h1 : (u x1 * v y1) * (u x2 * v y2) = (u x1 * u x2) * (v y1 * v y2) := by
    calc (u x1 * v y1) * (u x2 * v y2)
        = u x1 * (v y1 * (u x2 * v y2)) := Int.mul_assoc _ _ _
      _ = u x1 * ((u x2 * v y2) * v y1) := by rw [Int.mul_comm (v y1)]
      _ = u x1 * (u x2 * (v y2 * v y1)) := by rw [Int.mul_assoc]
      _ = (u x1 * u x2) * (v y2 * v y1) := (Int.mul_assoc _ _ _).symm
      _ = (u x1 * u x2) * (v y1 * v y2) := by rw [Int.mul_comm (v y2) (v y1)]
  have h2 : (u x1 * v y2) * (u x2 * v y1) = (u x1 * u x2) * (v y1 * v y2) := by
    calc (u x1 * v y2) * (u x2 * v y1)
        = u x1 * (v y2 * (u x2 * v y1)) := Int.mul_assoc _ _ _
      _ = u x1 * ((u x2 * v y1) * v y2) := by rw [Int.mul_comm (v y2)]
      _ = u x1 * (u x2 * (v y1 * v y2)) := by rw [Int.mul_assoc]
      _ = (u x1 * u x2) * (v y1 * v y2) := (Int.mul_assoc _ _ _).symm
  rw [h1, h2]
  omega
