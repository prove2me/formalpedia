-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm21_petz_canonical_means_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:40:52.927852+00:00
-- url     : https://prove2.me/submissions/0caae151-8e68-48ff-a336-1693ab415795

import Theorems.hex_b8.hex_67.Thm_FrechetJordanPetzMlsi_int_sq_nonneg

open FrechetJordanPetzMlsi

theorem solution (a b : Int) (ha : a > 0) (hb : b > 0) :
    let p := a * a
    let q := b * b
    (a * b * (p + q) - 2 * p * q = a * b * ((a - b) * (a - b))) /\
    ((a + b) * (a + b) - 4 * a * b = (a - b) * (a - b)) /\
    (2 * (p + q) - (a + b) * (a + b) = (a - b) * (a - b)) /\
    (a * b * ((a - b) * (a - b)) >= 0) := by
  have hab : a * b > 0 := Int.mul_pos ha hb
  have hsq : (a - b) * (a - b) >= 0 := int_sq_nonneg (a - b)
  have hm : a * b * ((a - b) * (a - b)) >= 0 := Int.mul_nonneg (by omega) hsq
  refine ⟨by grind, by grind, by grind, hm⟩
