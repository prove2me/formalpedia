-- Prove2me | solution 1 for WoodallTropicalFarkas.two_corner_13_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:52:01.219864+00:00
-- url     : https://prove2.me/submissions/2e6fb201-b846-468d-a1c1-c26c5cbe7c9c

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (m10 m12 m30 m31 m32 f0_1 f0_3 f1_1 f1_3 b0 b1 b2 b3 : Int)
    (hf0 : f0_1 + f0_3 = b0 + b1 + b2 + b3)
    (hf1 : f1_1 + f1_3 = b0 + b1 + b2 + b3)
    (ht0 : m10 + m30 = 3 * b0)
    (ht2 : m12 + m32 = 3 * b2) :
    (m10 + m12 + m30 + m31 + m32) + b1 + b2 + 2 * b3 - (f0_1 + f0_3 + f1_3) =
    (f1_1 - b1 + m31) + b0 + 2 * b2 := by
  omega
