-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.right_triangle_3_4_5_arith
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:05:13.371388+00:00
-- url     : https://prove2.me/submissions/1a3ee298-d71c-43f2-b532-777f384570d1

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution :
    min (3 * 3 : Nat) (4 * 4) = 9 ∧ 2 * 9 = 18 := by
  decide
