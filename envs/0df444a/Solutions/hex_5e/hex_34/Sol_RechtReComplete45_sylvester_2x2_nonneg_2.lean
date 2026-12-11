-- Prove2me | solution 2 for RechtReComplete45.sylvester_2x2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:02:39.723307+00:00
-- url     : https://prove2.me/submissions/3684cc77-9b84-4ccb-b597-365ec7230456

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (a b c x y : Int) (ha : a > 0) (hdet : a * c - b * b > 0) :
    a * x * x + 2 * b * x * y + c * y * y ≥ 0 := by
  have e : a * (a * x * x + 2 * b * x * y + c * y * y) = (a*x+b*y)*(a*x+b*y) + (a*c-b*b)*(y*y) := by grind
  have SQ : ∀ t : Int, 0 ≤ t * t := by
    intro t
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
      rwa [Int.neg_mul_neg] at this
  have h1 := SQ (a*x+b*y)
  have h2 := Int.mul_nonneg (Int.le_of_lt hdet) (SQ y)
  apply Int.not_lt.mp
  intro hc
  have h3 := Int.mul_neg_of_pos_of_neg ha hc
  omega
