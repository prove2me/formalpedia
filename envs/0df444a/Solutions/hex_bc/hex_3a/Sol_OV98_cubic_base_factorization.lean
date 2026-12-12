-- Prove2me | solution 1 for OV98.cubic_base_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:54:48.9859+00:00
-- url     : https://prove2.me/submissions/5d106755-36f8-4d75-abb7-ef88dd2d1715

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution (a d : Int) :
    2 * a ^ 3 + 3 * a ^ 2 * d - d ^ 3 = (a + d) ^ 2 * (2 * a - d) := by
  have h1 : (a + d) ^ 2 = a * a + 2 * (a * d) + d * d := by
    rw [Int.pow_succ, Int.pow_one, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d a]
    omega
  have h2 : a ^ 3 = a * (a * a) := by rw [Int.pow_succ, Int.pow_succ, Int.pow_one, Int.mul_comm]
  have h3 : a ^ 2 = a * a := by rw [Int.pow_succ, Int.pow_one]
  have h4 : d ^ 3 = d * (d * d) := by rw [Int.pow_succ, Int.pow_succ, Int.pow_one, Int.mul_comm]
  rw [h1, h2, h3, h4]
  simp only [Int.add_mul, Int.mul_sub]
  have c1 : a * a * (2 * a) = 2 * (a * (a * a)) := by
    rw [← Int.mul_assoc, Int.mul_comm (a * a) 2, Int.mul_assoc, Int.mul_comm (a * a) a]
  have c2 : 2 * (a * d) * (2 * a) = 4 * (a * a * d) := by
    have hstep1 : 2 * (a * d) * (2 * a) = 2 * (2 * (a * d * a)) := by
      rw [Int.mul_assoc 2 (a * d) (2 * a), Int.mul_left_comm (a * d) 2 a]
    have hstep2 : a * d * a = a * a * d := by rw [Int.mul_right_comm a d a]
    rw [hstep1, hstep2, ← Int.mul_assoc 2 2]
    rfl
  have c3 : 2 * (a * d) * d = 2 * (a * (d * d)) := by rw [Int.mul_assoc, Int.mul_assoc]
  have c4 : d * d * (2 * a) = 2 * (a * (d * d)) := by rw [Int.mul_comm (d * d) (2 * a), Int.mul_assoc]
  have c5 : d * d * d = d * (d * d) := Int.mul_comm (d * d) d
  have c6 : 3 * (a * a) * d = 3 * (a * a * d) := Int.mul_assoc 3 (a * a) d
  omega
