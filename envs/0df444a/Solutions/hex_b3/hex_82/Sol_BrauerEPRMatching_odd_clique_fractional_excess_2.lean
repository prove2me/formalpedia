-- Prove2me | solution 2 for BrauerEPRMatching.odd_clique_fractional_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:03:06.825283+00:00
-- url     : https://prove2.me/submissions/01510b54-d15e-4d5f-8036-b4a1c9efe90a

import Theorems.hex_65.hex_b4.Thm_BrauerEPRMatching_mul_reassoc4

open BrauerEPRMatching

theorem solution (r d : Int) :
    (2 * r + 1) * (2 * r + d - 1) - 2 * (r * (2 * r + d)) = d - 1 := by
  rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add, Int.mul_add]
  have h1 : (2 * r) * (2 * r) = 4 * (r * r) := by rw [mul_reassoc4 2 r 2 r]; rfl
  have h2 : r * (2 * r) = 2 * (r * r) := by rw [Int.mul_comm r (2 * r), Int.mul_assoc]
  have h3 : (2 * r) * d = 2 * (r * d) := Int.mul_assoc 2 r d
  have h4 : (2 * r) * 1 = 2 * r := Int.mul_one (2 * r)
  omega
