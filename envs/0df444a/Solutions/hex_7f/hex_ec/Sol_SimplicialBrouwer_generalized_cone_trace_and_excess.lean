-- Prove2me | solution 1 for SimplicialBrouwer.generalized_cone_trace_and_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:43:51.946869+00:00
-- url     : https://prove2.me/submissions/80b40a82-029d-414e-8fc7-736e9f920598

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem solution (r m B : Int) :
    (r * ((m + 1) * B) + (m - r) * B = (r + 1) * (m * B)) ∧
    (2 * r * ((m + 1) * B) - (r + 1) * (m * B) = ((r - 1) * m + 2 * r) * B) := by
  have h1 : (m + 1) * B = m * B + B := by rw [Int.add_mul, Int.one_mul]
  have h2 : (r + 1) * (m * B) = r * (m * B) + m * B := by rw [Int.add_mul, Int.one_mul]
  have h3 : (m - r) * B = m * B - r * B := Int.sub_mul m r B
  have h4 : ((r - 1) * m + 2 * r) * B = r * (m * B) - m * B + 2 * (r * B) := by
    rw [Int.add_mul, Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_assoc r m B, Int.mul_assoc 2 r B]
  constructor
  · rw [h1, Int.mul_add, h2, h3]
    omega
  · rw [h1, Int.mul_add, Int.mul_assoc 2 r (m * B), Int.mul_assoc 2 r B, h2, h4]
    omega
