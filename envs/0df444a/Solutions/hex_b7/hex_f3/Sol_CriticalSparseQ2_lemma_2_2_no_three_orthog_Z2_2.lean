-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_2_no_three_orthog_Z2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:06:23.66794+00:00
-- url     : https://prove2.me/submissions/5fbbd334-746d-46b1-a773-cdd0b2cd27f1

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_56.hex_ff.Thm_CriticalSparseQ2_int_mul4_swap
import Theorems.hex_24.hex_05.Thm_CriticalSparseQ2_int_sq_nonneg

open CriticalSparseQ2

theorem solution (x1 y1 x2 y2 x3 y3 : Int)
    (h1 : x1 ≠ 0 ∨ y1 ≠ 0)
    (h2 : x2 ≠ 0 ∨ y2 ≠ 0)
    (h3 : x3 ≠ 0 ∨ y3 ≠ 0)
    (h12 : x1 * x2 + y1 * y2 = 0)
    (h13 : x1 * x3 + y1 * y3 = 0)
    (h23 : x2 * x3 + y2 * y3 = 0) : False := by
  -- From h12 and h13, (x1*x2 + y1*y2)*y3 - (x1*x3 + y1*y3)*y2 = x1*(x2*y3 - x3*y2) = 0
  -- and similarly y1*(x2*y3 - x3*y2) = 0, so det = x2*y3 - x3*y2 = 0!
  have hdet_x1 : x1 * (x2 * y3 - x3 * y2) = 0 := by
    have e : x1 * (x2 * y3 - x3 * y2) = (x1 * x2 + y1 * y2) * y3 - (x1 * x3 + y1 * y3) * y2 := by
      rw [Int.mul_sub, Int.add_mul, Int.add_mul]
      have a1 : x1 * (x2 * y3) = x1 * x2 * y3 := (Int.mul_assoc _ _ _).symm
      have a2 : x1 * (x3 * y2) = x1 * x3 * y2 := (Int.mul_assoc _ _ _).symm
      have a3 : y1 * y2 * y3 = y1 * y3 * y2 := by
        rw [Int.mul_assoc, Int.mul_comm y2 y3, ← Int.mul_assoc]
      rw [a1, a2, a3]; omega
    rw [e, h12, h13]; simp
  have hdet_y1 : y1 * (x2 * y3 - x3 * y2) = 0 := by
    have e : y1 * (x2 * y3 - x3 * y2) = (x1 * x3 + y1 * y3) * x2 - (x1 * x2 + y1 * y2) * x3 := by
      rw [Int.mul_sub, Int.add_mul, Int.add_mul]
      have a1 : y1 * (x2 * y3) = y1 * y3 * x2 := by
        rw [Int.mul_comm x2 y3, ← Int.mul_assoc]
      have a2 : y1 * (x3 * y2) = y1 * y2 * x3 := by
        rw [Int.mul_comm x3 y2, ← Int.mul_assoc]
      have a3 : x1 * x3 * x2 = x1 * x2 * x3 := by
        rw [Int.mul_assoc, Int.mul_comm x3 x2, ← Int.mul_assoc]
      rw [a1, a2, a3]; omega
    rw [e, h12, h13]; simp
  have hdet : x2 * y3 - x3 * y2 = 0 := by
    rcases h1 with hx1 | hy1
    · rcases Int.mul_eq_zero.mp hdet_x1 with h | h
      · exact False.elim (hx1 h)
      · exact h
    · rcases Int.mul_eq_zero.mp hdet_y1 with h | h
      · exact False.elim (hy1 h)
      · exact h
  -- Now (x2*x3 + y2*y3)^2 + (x2*y3 - x3*y2)^2 = (x2^2 + y2^2) * (x3^2 + y3^2) = 0!
  have hsq : (x2 * x2 + y2 * y2) * (x3 * x3 + y3 * y3) =
      (x2 * x3 + y2 * y3) * (x2 * x3 + y2 * y3) + (x2 * y3 - x3 * y2) * (x2 * y3 - x3 * y2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : x2 * x2 * (x3 * x3) = x2 * x3 * (x2 * x3) := by
      rw [int_mul4_swap x2 x2 x3 x3]
    have t2 : y2 * y2 * (y3 * y3) = y2 * y3 * (y2 * y3) := by
      rw [int_mul4_swap y2 y2 y3 y3]
    have t3 : x2 * x2 * (y3 * y3) = x2 * y3 * (x2 * y3) := by
      rw [int_mul4_swap x2 x2 y3 y3]
    have t4 : y2 * y2 * (x3 * x3) = x3 * y2 * (x3 * y2) := by
      rw [Int.mul_comm (y2 * y2) (x3 * x3), int_mul4_swap x3 x3 y2 y2]
    have c1 : x2 * x3 * (y2 * y3) = x2 * y3 * (x3 * y2) := by
      rw [int_mul4_swap x2 x3 y2 y3]
    have c2 : y2 * y3 * (x2 * x3) = x3 * y2 * (x2 * y3) := by
      rw [Int.mul_comm (y2 * y3) (x2 * x3), Int.mul_comm (x3 * y2) (x2 * y3)]
      exact c1
    rw [t1, t2, t3, t4, c1, c2]
    omega
  rw [h23, hdet] at hsq
  simp only [Int.mul_zero, Int.add_zero] at hsq
  have hpos : ∀ a b : Int, (a ≠ 0 ∨ b ≠ 0) → 0 < a * a + b * b := by
    intro a b hab
    have ha : 0 ≤ a * a := int_sq_nonneg a
    have hb : 0 ≤ b * b := int_sq_nonneg b
    rcases hab with ha0 | hb0
    · have : a * a ≠ 0 := fun hz => ha0 (by rcases Int.mul_eq_zero.mp hz with h | h <;> exact h)
      omega
    · have : b * b ≠ 0 := fun hz => hb0 (by rcases Int.mul_eq_zero.mp hz with h | h <;> exact h)
      omega
  have hp2 := hpos x2 y2 h2
  have hp3 := hpos x3 y3 h3
  have hprod : 0 < (x2 * x2 + y2 * y2) * (x3 * x3 + y3 * y3) := Int.mul_pos hp2 hp3
  omega
