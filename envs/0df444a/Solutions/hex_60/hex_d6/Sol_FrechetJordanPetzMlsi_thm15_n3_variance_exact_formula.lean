-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm15_n3_variance_exact_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:39:24.049045+00:00
-- url     : https://prove2.me/submissions/07830dd3-9132-4ff9-a499-20e5e0e90c43

import Theorems.hex_b8.hex_67.Thm_FrechetJordanPetzMlsi_int_sq_nonneg

open FrechetJordanPetzMlsi

theorem solution (a : Int) :
    3 * (1 + a * a) - (1 + a) * (1 + a) = 2 * (a * a - a + 1) /\
    2 * (a * a - a + 1) >= 2 := by
  have hsq : 4 * (a * a - a + 1) = (2 * a - 1) * (2 * a - 1) + 3 := by grind
  have hnn : 0 <= (2 * a - 1) * (2 * a - 1) := int_sq_nonneg (2 * a - 1)
  refine ⟨by grind, by omega⟩
