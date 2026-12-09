-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_2_no_three_orthog_Z2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:35:36.396639+00:00
-- url     : https://prove2.me/submissions/fd5090e4-92f5-4906-be22-ec3e5e4f719a

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

open CriticalSparseQ2

theorem solution (x1 y1 x2 y2 x3 y3 : Int)
    (h1 : x1 ≠ 0 ∨ y1 ≠ 0)
    (h2 : x2 ≠ 0 ∨ y2 ≠ 0)
    (h3 : x3 ≠ 0 ∨ y3 ≠ 0)
    (h12 : x1 * x2 + y1 * y2 = 0)
    (h13 : x1 * x3 + y1 * y3 = 0)
    (h23 : x2 * x3 + y2 * y3 = 0) : False := by
  have hx : x1 * (x2 * y3 - x3 * y2) = 0 := by linear_combination y3 * h12 - y2 * h13
  have hy : y1 * (x2 * y3 - x3 * y2) = 0 := by linear_combination -x3 * h12 + x2 * h13
  have hc : x2 * y3 - x3 * y2 = 0 := by
    rcases h1 with h | h
    · exact (mul_eq_zero.mp hx).resolve_left h
    · exact (mul_eq_zero.mp hy).resolve_left h
  have hp : (x2 * x2 + y2 * y2) * (x3 * x3 + y3 * y3) = 0 := by
    linear_combination (x2 * x3 + y2 * y3) * h23 + (x2 * y3 - x3 * y2) * hc
  rcases mul_eq_zero.mp hp with h | h
  · rcases h2 with h' | h'
    · have : 0 < x2 * x2 := mul_self_pos.mpr h'
      nlinarith [mul_self_nonneg y2]
    · have : 0 < y2 * y2 := mul_self_pos.mpr h'
      nlinarith [mul_self_nonneg x2]
  · rcases h3 with h' | h'
    · have : 0 < x3 * x3 := mul_self_pos.mpr h'
      nlinarith [mul_self_nonneg y3]
    · have : 0 < y3 * y3 := mul_self_pos.mpr h'
      nlinarith [mul_self_nonneg x3]
