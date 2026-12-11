-- Prove2me | solution 3 for RechtReComplete45.sylvester_2x2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:33:17.506817+00:00
-- url     : https://prove2.me/submissions/27fe3aac-aa6f-4b10-a14f-b5be96e85b10

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (a b c x y : Int) (ha : a > 0) (hdet : a * c - b * b > 0) :
    a * x * x + 2 * b * x * y + c * y * y ≥ 0 := by
  have hid : a * (a * x * x + 2 * b * x * y + c * y * y) =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by grind
  have hs1 : (a * x + b * y) * (a * x + b * y) ≥ 0 := by
    rcases Int.le_total 0 (a * x + b * y) with h | h
    · exact Int.mul_nonneg h h
    · have hn : -(a * x + b * y) ≥ 0 := by omega
      have eq : (a * x + b * y) * (a * x + b * y) = (-(a * x + b * y)) * (-(a * x + b * y)) := by
        rw [Int.neg_mul_neg]
      rw [eq]; exact Int.mul_nonneg hn hn
  have hy2 : y * y ≥ 0 := by
    rcases Int.le_total 0 y with h | h
    · exact Int.mul_nonneg h h
    · have hn : -y ≥ 0 := by omega
      have eq : y * y = (-y) * (-y) := by rw [Int.neg_mul_neg]
      rw [eq]; exact Int.mul_nonneg hn hn
  have hs2 : (a * c - b * b) * (y * y) ≥ 0 := Int.mul_nonneg (by omega) hy2
  have hprod : a * (a * x * x + 2 * b * x * y + c * y * y) ≥ 0 := by omega
  rcases Int.le_total 0 (a * x * x + 2 * b * x * y + c * y * y) with h | h
  · exact h
  · have hqneg : -(a * x * x + 2 * b * x * y + c * y * y) ≥ 0 := by omega
    have hmul : a * (-(a * x * x + 2 * b * x * y + c * y * y)) ≥ 0 := Int.mul_nonneg (by omega) hqneg
    have hneg : a * (a * x * x + 2 * b * x * y + c * y * y) ≤ 0 := by
      have : a * (-(a * x * x + 2 * b * x * y + c * y * y)) = -(a * (a * x * x + 2 * b * x * y + c * y * y)) :=
        Int.mul_neg ..
      omega
    have hzero : a * (a * x * x + 2 * b * x * y + c * y * y) = 0 := by omega
    rcases Int.mul_eq_zero.mp hzero with h1 | h2
    · omega
    · omega
