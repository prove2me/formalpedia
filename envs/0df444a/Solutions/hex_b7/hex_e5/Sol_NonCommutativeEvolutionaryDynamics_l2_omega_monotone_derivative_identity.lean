-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.l2_omega_monotone_derivative_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:48:56.478431+00:00
-- url     : https://prove2.me/submissions/6a221004-bfc0-4594-889b-a8b84fcf0ff9

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (p q : Int) :
    (2 * p * q - 3 * p * p) * (4 * p - 2 * q) - 4 * p * p * (q - p)
    = -2 * p * (4 * p * p - 5 * p * q + 2 * q * q) := by
  have hL : (2 * p * q - 3 * p * p) * (4 * p - 2 * q) - 4 * p * p * (q - p)
      = (-8) * (p * p * p) + 10 * (p * p * q) - 4 * (p * q * q) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : 2 * p * q * (4 * p) = 8 * (p * p * q) := by
      have hn : (2 : Int) * 4 = 8 := by decide
      calc 2 * p * q * (4 * p) = (2 * 4) * (p * p * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 8 * (p * p * q) := by rw [hn]
    have c2 : 2 * p * q * (2 * q) = 4 * (p * q * q) := by
      have hn : (2 : Int) * 2 = 4 := by decide
      calc 2 * p * q * (2 * q) = (2 * 2) * (p * q * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * (p * q * q) := by rw [hn]
    have c3 : 3 * p * p * (4 * p) = 12 * (p * p * p) := by
      have hn : (3 : Int) * 4 = 12 := by decide
      calc 3 * p * p * (4 * p) = (3 * 4) * (p * p * p) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 12 * (p * p * p) := by rw [hn]
    have c4 : 3 * p * p * (2 * q) = 6 * (p * p * q) := by
      have hn : (3 : Int) * 2 = 6 := by decide
      calc 3 * p * p * (2 * q) = (3 * 2) * (p * p * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 6 * (p * p * q) := by rw [hn]
    have c5 : 4 * p * p * q = 4 * (p * p * q) := by simp only [Int.mul_assoc]
    have c6 : 4 * p * p * p = 4 * (p * p * p) := by simp only [Int.mul_assoc]
    rw [c1, c2, c3, c4, c5, c6]; omega
  have hR : -2 * p * (4 * p * p - 5 * p * q + 2 * q * q)
      = (-8) * (p * p * p) + 10 * (p * p * q) - 4 * (p * q * q) := by
    rw [Int.mul_add, Int.mul_sub]
    have d1 : -2 * p * (4 * p * p) = (-8) * (p * p * p) := by
      have hn : (-2 : Int) * 4 = -8 := by decide
      calc -2 * p * (4 * p * p) = ((-2) * 4) * (p * p * p) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (-8) * (p * p * p) := by rw [hn]
    have d2 : -2 * p * (5 * p * q) = (-10) * (p * p * q) := by
      have hn : (-2 : Int) * 5 = -10 := by decide
      calc -2 * p * (5 * p * q) = ((-2) * 5) * (p * p * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (-10) * (p * p * q) := by rw [hn]
    have d3 : -2 * p * (2 * q * q) = (-4) * (p * q * q) := by
      have hn : (-2 : Int) * 2 = -4 := by decide
      calc -2 * p * (2 * q * q) = ((-2) * 2) * (p * q * q) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (-4) * (p * q * q) := by rw [hn]
    rw [d1, d2, d3]; omega
  rw [hL, hR]
