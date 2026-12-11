-- Prove2me | solution 2 for OV96.k3_effective_resistance_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:19:02.887474+00:00
-- url     : https://prove2.me/submissions/98ace142-30d7-463f-8941-071f273446fe

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_16.hex_e9.Thm_OV96_int_sq_nonneg

open OV96

theorem solution (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (3 * (a * a * (b + c) + b * b * (c + a) + c * c * (a + b))
      - 2 * (a + b + c) * (a * b + b * c + c * a) =
      c * ((a - b) * (a - b)) + a * ((b - c) * (b - c)) + b * ((c - a) * (c - a))) ∧
    (0 ≤ 3 * (a * a * (b + c) + b * b * (c + a) + c * c * (a + b))
      - 2 * (a + b + c) * (a * b + b * c + c * a)) := by
  have hid : 3 * (a * a * (b + c) + b * b * (c + a) + c * c * (a + b))
      - 2 * (a + b + c) * (a * b + b * c + c * a) =
      c * ((a - b) * (a - b)) + a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) := by
    have sq : ∀ x y : Int, (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      intro x y
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : y * x = x * y := Int.mul_comm y x
      omega
    rw [sq a b, sq b c, sq c a]
    have r1 : c * (a * a - 2 * (a * b) + b * b) = a * a * c + b * b * c - 2 * (a * b * c) := by
      rw [Int.mul_add, Int.mul_sub]
      have m1 : c * (a * a) = a * a * c := Int.mul_comm c (a * a)
      have m2 : c * (b * b) = b * b * c := Int.mul_comm c (b * b)
      have m3 : c * (2 * (a * b)) = 2 * (a * b * c) := by
        calc c * (2 * (a * b)) = 2 * (a * b) * c := Int.mul_comm _ _
          _ = 2 * (a * b * c) := Int.mul_assoc 2 (a * b) c
      omega
    have r2 : a * (b * b - 2 * (b * c) + c * c) = b * b * a + c * c * a - 2 * (a * b * c) := by
      rw [Int.mul_add, Int.mul_sub]
      have m1 : a * (b * b) = b * b * a := Int.mul_comm a (b * b)
      have m2 : a * (c * c) = c * c * a := Int.mul_comm a (c * c)
      have m3 : a * (2 * (b * c)) = 2 * (a * b * c) := by
        calc a * (2 * (b * c)) = (a * 2) * (b * c) := by rw [← Int.mul_assoc]
          _ = (2 * a) * (b * c) := by rw [Int.mul_comm a 2]
          _ = 2 * (a * (b * c)) := by rw [Int.mul_assoc]
          _ = 2 * (a * b * c) := by rw [← Int.mul_assoc a b c]
      omega
    have r3 : b * (c * c - 2 * (c * a) + a * a) = c * c * b + a * a * b - 2 * (a * b * c) := by
      rw [Int.mul_add, Int.mul_sub]
      have m1 : b * (c * c) = c * c * b := Int.mul_comm b (c * c)
      have m2 : b * (a * a) = a * a * b := Int.mul_comm b (a * a)
      have m3 : b * (2 * (c * a)) = 2 * (a * b * c) := by
        calc b * (2 * (c * a)) = (b * 2) * (c * a) := by rw [← Int.mul_assoc]
          _ = (2 * b) * (a * c) := by rw [Int.mul_comm b 2, Int.mul_comm c a]
          _ = 2 * (b * (a * c)) := by rw [Int.mul_assoc]
          _ = 2 * (b * a * c) := by rw [← Int.mul_assoc b a c]
          _ = 2 * (a * b * c) := by rw [Int.mul_comm b a]
      omega
    have l1 : a * a * (b + c) = a * a * b + a * a * c := Int.mul_add _ _ _
    have l2 : b * b * (c + a) = b * b * c + b * b * a := Int.mul_add _ _ _
    have l3 : c * c * (a + b) = c * c * a + c * c * b := Int.mul_add _ _ _
    have l4 : (a + b + c) * (a * b + b * c + c * a) =
        a * a * b + a * a * c + b * b * c + b * b * a + c * c * a + c * c * b + 3 * (a * b * c) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have t1 : a * (a * b) = a * a * b := by rw [← Int.mul_assoc]
      have t2 : a * (b * c) = a * b * c := by rw [← Int.mul_assoc]
      have t3 : a * (c * a) = a * a * c := by
        calc a * (c * a) = a * (a * c) := by rw [Int.mul_comm c a]
          _ = a * a * c := by rw [← Int.mul_assoc]
      have t4 : b * (a * b) = b * b * a := by
        calc b * (a * b) = b * (b * a) := by rw [Int.mul_comm a b]
          _ = b * b * a := by rw [← Int.mul_assoc]
      have t5 : b * (b * c) = b * b * c := by rw [← Int.mul_assoc]
      have t6 : b * (c * a) = a * b * c := by
        calc b * (c * a) = b * (a * c) := by rw [Int.mul_comm c a]
          _ = b * a * c := by rw [← Int.mul_assoc]
          _ = a * b * c := by rw [Int.mul_comm b a]
      have t7 : c * (a * b) = a * b * c := Int.mul_comm c (a * b)
      have t8 : c * (b * c) = c * c * b := by
        calc c * (b * c) = c * (c * b) := by rw [Int.mul_comm b c]
          _ = c * c * b := by rw [← Int.mul_assoc]
      have t9 : c * (c * a) = c * c * a := by rw [← Int.mul_assoc]
      omega
    have l5 : 2 * (a + b + c) * (a * b + b * c + c * a) =
        2 * ((a + b + c) * (a * b + b * c + c * a)) := Int.mul_assoc 2 _ _
    omega
  have hnn : 0 ≤ c * ((a - b) * (a - b)) + a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) := by
    have s1 := Int.mul_nonneg hc (int_sq_nonneg (a - b))
    have s2 := Int.mul_nonneg ha (int_sq_nonneg (b - c))
    have s3 := Int.mul_nonneg hb (int_sq_nonneg (c - a))
    omega
  exact ⟨hid, by rw [hid]; exact hnn⟩
