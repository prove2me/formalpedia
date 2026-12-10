-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.kd_sos_specific_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:04:56.443184+00:00
-- url     : https://prove2.me/submissions/3a4ca60e-e390-433e-9f15-674b39ef0472

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution :
    (3^3 - 3^2 + 4*3 - 1 : Int) = 29 ∧ 3 * 5^2 = 75 ∧
    (4^3 - 4^2 + 4*4 - 1 : Int) * 16 = 7 * (4 * 6^2) ∧
    (5^3 - 5^2 + 4*5 - 1 : Int) * 35 = 17 * (5 * 7^2) ∧
    (6^3 - 6^2 + 4*6 - 1 : Int) = 203 ∧ 6 * 8^2 = 384 := by
  decide
