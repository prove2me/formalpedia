-- Prove2me | solution 1 for QuantumEpidemiology.T15_lorentzian_constructive_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:24:14.498018+00:00
-- url     : https://prove2.me/submissions/baeb7a6e-0c75-473e-bcf7-d8361f9ad29d

import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int
import Theorems.hex_1c.hex_38.Thm_QuantumEpidemiology_two_mul_eq

open QuantumEpidemiology

theorem solution (bs g w1sq w2sq : Int)
    (hbs : 0 < bs) (hg : 0 < g) (hinc : w1sq < w2sq) :
    bs * (2 * g * g + w2sq) * (g * g + w1sq) < bs * (2 * g * g + w1sq) * (g * g + w2sq) := by
  have hdiff : (2 * g * g + w1sq) * (g * g + w2sq) - (2 * g * g + w2sq) * (g * g + w1sq) =
      g * g * (w2sq - w1sq) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have c1 : w1sq * w2sq = w2sq * w1sq := Int.mul_comm w1sq w2sq
    have c2 : w1sq * (g * g) = g * g * w1sq := Int.mul_comm w1sq (g * g)
    have c3 : w2sq * (g * g) = g * g * w2sq := Int.mul_comm w2sq (g * g)
    have c4 : 2 * g * g * w2sq = 2 * (g * g * w2sq) := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have c5 : 2 * g * g * w1sq = 2 * (g * g * w1sq) := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    rw [c1, c2, c3, c4, c5, two_mul_eq (g * g * w2sq), two_mul_eq (g * g * w1sq)]
    omega
  have hgg : 0 < g * g := mul_pos_int hg hg
  have hp : 0 < bs * ((2 * g * g + w1sq) * (g * g + w2sq) - (2 * g * g + w2sq) * (g * g + w1sq)) := by
    rw [hdiff]; exact mul_pos_int hbs (mul_pos_int hgg (by omega))
  rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc] at hp
  omega
