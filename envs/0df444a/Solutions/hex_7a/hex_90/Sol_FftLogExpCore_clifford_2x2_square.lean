-- Prove2me | solution 1 for FftLogExpCore.clifford_2x2_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:54:30.013193+00:00
-- url     : https://prove2.me/submissions/34154280-7eca-478b-b0a8-68b6578c5d18

import Definitions.hex_8c.hex_ba.Def_FftLogExpCore_8DAB2R

open FftLogExpCore

theorem solution (a b c : Int) :
    (a * a + b * c = a * a + b * c) ∧
    (a * b + b * (-a) = 0) ∧
    (c * a + (-a) * c = 0) ∧
    (c * b + (-a) * (-a) = a * a + b * c) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [Int.mul_neg, Int.mul_comm b a]; omega
  · rw [Int.neg_mul, Int.mul_comm c a]; omega
  · rw [Int.neg_mul_neg, Int.mul_comm c b]; omega
