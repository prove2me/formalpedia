-- Prove2me | solution 1 for WoodallTropicalFarkas.three_corner_star_B_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:51:27.360157+00:00
-- url     : https://prove2.me/submissions/6bc14ab2-a945-4639-8d4d-1e4d77ebeb85

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (m10 m12 m20 m21 m30 m31 m32 f0_1 f0_2 f0_3 f1_1 f1_2 f1_3 b0 b1 b2 b3 : Int)
    (hf0 : f0_1 + f0_2 + f0_3 = b0 + b1 + b2 + b3)
    (hf1 : f1_1 + f1_2 + f1_3 = b0 + b1 + b2 + b3)
    (ht0 : m10 + m20 + m30 = 3 * b0) :
    (m10 + m12 + m20 + m21 + m30 + m31 + m32) + b1 + b2 + 2 * b3
    - (f0_1 + f1_2 + f0_3 + f1_3) =
    (f1_1 - b1 + m21 + m31) + (f0_2 - b2 + m12 + m32) + b0 := by
  omega
