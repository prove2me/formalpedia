-- Prove2me | solution 1 for SchmidtHolonomyMatching.T10_unitary_trace_le_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:34:38.828012+00:00
-- url     : https://prove2.me/submissions/0a6d9b56-d3d4-410e-84bf-8c7f8ee0bc52

import Theorems.hex_a1.hex_dd.Thm_SchmidtHolonomyMatching_sq_nonneg_int

open SchmidtHolonomyMatching

theorem solution (a b d : Int) (hd : 0 ≤ d) (h : a * a + b * b ≤ d * d) :
    a ≤ d := by
  have hb : 0 ≤ b * b := sq_nonneg_int b
  have ha : a * a ≤ d * d := by omega
  by_cases hle : a ≤ d
  · exact hle
  · have hgt : d < a := by omega
    have ha0 : 0 < a := by omega
    by_cases hd0 : d = 0
    · subst hd0
      have hpos : 0 < a * a := Int.mul_pos ha0 ha0
      omega
    · have hdpos : 0 < d := by omega
      have h1 : d * d < a * d := Int.mul_lt_mul_of_pos_right hgt hdpos
      have h2 : a * d < a * a := Int.mul_lt_mul_of_pos_left hgt ha0
      omega
