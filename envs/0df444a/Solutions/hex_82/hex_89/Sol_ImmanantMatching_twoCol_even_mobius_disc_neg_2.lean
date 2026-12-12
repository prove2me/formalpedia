-- Prove2me | solution 2 for ImmanantMatching.twoCol_even_mobius_disc_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:00:46.436103+00:00
-- url     : https://prove2.me/submissions/4be48e9e-8297-4634-8adf-cffb0496ab74

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (m : Int) (hm : m ≥ 2) :
    (2 * m * (m - 2)) ^ 2 - 4 * (m * (m - 1)) ^ 2 = -4 * m ^ 2 * (2 * m - 3) ∧
    -4 * m ^ 2 * (2 * m - 3) < 0 := by
  constructor
  · grind
  · have hm2 : m * m ≥ 4 := Int.mul_le_mul hm hm (by decide) (by omega)
    have h2m3 : 2 * m - 3 ≥ 1 := by omega
    have hprod : (m * m) * (2 * m - 3) ≥ 4 := Int.mul_le_mul hm2 h2m3 (by decide) (by omega)
    grind
