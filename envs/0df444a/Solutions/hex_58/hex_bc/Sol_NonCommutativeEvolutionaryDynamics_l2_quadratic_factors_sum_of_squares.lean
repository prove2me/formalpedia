-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l2_quadratic_factors_sum_of_squares
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:47:49.893772+00:00
-- url     : https://prove2.me/submissions/53e6a724-51a4-4142-b09e-f29aa80e3dac

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (p q : Int) :
    16 * (4 * p * p - 3 * p * q + q * q) = (8 * p - 3 * q) * (8 * p - 3 * q) + 7 * q * q ∧
    16 * (4 * p * p - 5 * p * q + 2 * q * q) = (8 * p - 5 * q) * (8 * p - 5 * q) + 7 * q * q := by
  constructor
  · have hL : 16 * (4 * p * p - 3 * p * q + q * q) = 64 * (p * p) - 48 * (p * q) + 16 * (q * q) := by
      rw [Int.mul_add, Int.mul_sub]
      have a1 : 16 * (4 * p * p) = 64 * (p * p) := by simp only [Int.mul_assoc]; omega
      have a2 : 16 * (3 * p * q) = 48 * (p * q) := by simp only [Int.mul_assoc]; omega
      have a3 : 16 * (q * q) = 16 * (q * q) := rfl
      rw [a1, a2, a3]
    have hR : (8 * p - 3 * q) * (8 * p - 3 * q) + 7 * q * q = 64 * (p * p) - 48 * (p * q) + 16 * (q * q) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have b1 : 8 * p * (8 * p) = 64 * (p * p) := by
        have hn : (8 : Int) * 8 = 64 := by decide
        calc 8 * p * (8 * p) = (8 * 8) * (p * p) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 64 * (p * p) := by rw [hn]
      have b2 : 8 * p * (3 * q) = 24 * (p * q) := by
        have hn : (8 : Int) * 3 = 24 := by decide
        calc 8 * p * (3 * q) = (8 * 3) * (p * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 24 * (p * q) := by rw [hn]
      have b3 : 3 * q * (8 * p) = 24 * (p * q) := by
        have hn : (3 : Int) * 8 = 24 := by decide
        calc 3 * q * (8 * p) = (3 * 8) * (p * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 24 * (p * q) := by rw [hn]
      have b4 : 3 * q * (3 * q) = 9 * (q * q) := by
        have hn : (3 : Int) * 3 = 9 := by decide
        calc 3 * q * (3 * q) = (3 * 3) * (q * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 9 * (q * q) := by rw [hn]
      have b5 : 7 * q * q = 7 * (q * q) := by simp only [Int.mul_assoc]
      rw [b1, b2, b3, b4, b5]; omega
    rw [hL, hR]
  · have hL : 16 * (4 * p * p - 5 * p * q + 2 * q * q) = 64 * (p * p) - 80 * (p * q) + 32 * (q * q) := by
      rw [Int.mul_add, Int.mul_sub]
      have a1 : 16 * (4 * p * p) = 64 * (p * p) := by simp only [Int.mul_assoc]; omega
      have a2 : 16 * (5 * p * q) = 80 * (p * q) := by simp only [Int.mul_assoc]; omega
      have a3 : 16 * (2 * q * q) = 32 * (q * q) := by simp only [Int.mul_assoc]; omega
      rw [a1, a2, a3]
    have hR : (8 * p - 5 * q) * (8 * p - 5 * q) + 7 * q * q = 64 * (p * p) - 80 * (p * q) + 32 * (q * q) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have b1 : 8 * p * (8 * p) = 64 * (p * p) := by
        have hn : (8 : Int) * 8 = 64 := by decide
        calc 8 * p * (8 * p) = (8 * 8) * (p * p) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 64 * (p * p) := by rw [hn]
      have b2 : 8 * p * (5 * q) = 40 * (p * q) := by
        have hn : (8 : Int) * 5 = 40 := by decide
        calc 8 * p * (5 * q) = (8 * 5) * (p * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 40 * (p * q) := by rw [hn]
      have b3 : 5 * q * (8 * p) = 40 * (p * q) := by
        have hn : (5 : Int) * 8 = 40 := by decide
        calc 5 * q * (8 * p) = (5 * 8) * (p * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 40 * (p * q) := by rw [hn]
      have b4 : 5 * q * (5 * q) = 25 * (q * q) := by
        have hn : (5 : Int) * 5 = 25 := by decide
        calc 5 * q * (5 * q) = (5 * 5) * (q * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 25 * (q * q) := by rw [hn]
      have b5 : 7 * q * q = 7 * (q * q) := by simp only [Int.mul_assoc]
      rw [b1, b2, b3, b4, b5]; omega
    rw [hL, hR]
