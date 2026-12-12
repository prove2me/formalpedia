-- Prove2me | solution 2 for ImmanantMatching.twoCol_odd_mobius_disc_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:00:58.083053+00:00
-- url     : https://prove2.me/submissions/129b114c-af80-4375-be8d-2baeeeb255c7

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (m : Int) (hm : m ≥ 2) :
    (2 * m * (m - 1)) ^ 2 - 4 * ((m + 2) * (m - 1)) * (m * (m - 1)) = -8 * m * (m - 1) ^ 2 ∧
    -8 * m * (m - 1) ^ 2 < 0 := by
  constructor
  · grind
  · have h1 : m - 1 ≥ 1 := by omega
    have hm1 : (m - 1) * (m - 1) ≥ 1 := Int.mul_le_mul h1 h1 (by decide) (by omega)
    have hprod : m * ((m - 1) * (m - 1)) ≥ 2 := Int.mul_le_mul hm hm1 (by decide) (by omega)
    grind
