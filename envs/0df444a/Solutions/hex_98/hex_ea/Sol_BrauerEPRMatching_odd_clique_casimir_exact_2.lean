-- Prove2me | solution 2 for BrauerEPRMatching.odd_clique_casimir_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:57:43.665883+00:00
-- url     : https://prove2.me/submissions/930ad69f-e514-48df-bc1b-ff10306293be

import Theorems.hex_65.hex_b4.Thm_BrauerEPRMatching_mul_reassoc4

open BrauerEPRMatching

theorem solution (r d : Int) :
    (2 * r + 1) * (2 * r + d - 1) - (d - 1) = 2 * (r * (2 * r + 1) + (d - 1) * r) := by
  have hL : (2 * r + 1) * (2 * r + d - 1) - (d - 1) = 4 * (r * r) + 2 * (r * d) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_add]
    have ha : (2 * r) * (2 * r) = 4 * (r * r) := by rw [mul_reassoc4 2 r 2 r]; rfl
    have hb : (2 * r) * d = 2 * (r * d) := Int.mul_assoc 2 r d
    have hc : (2 * r) * 1 = 2 * r := Int.mul_one (2 * r)
    omega
  have hR : 2 * (r * (2 * r + 1) + (d - 1) * r) = 4 * (r * r) + 2 * (r * d) := by
    rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_comm d r]
    have ha : r * (2 * r) = 2 * (r * r) := by
      rw [Int.mul_comm r (2 * r), Int.mul_assoc]
    rw [ha]
    omega
  omega
