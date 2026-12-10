-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.ortho_tetrahedron_2_3_5_arith
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:05:24.704369+00:00
-- url     : https://prove2.me/submissions/c817f8e2-062c-43d7-9676-9d936daf4f92

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution :
    min (2 * 2 : Nat) (min (3 * 3) (5 * 5)) = 4 ∧ 2 * 4 = 8 := by
  decide
