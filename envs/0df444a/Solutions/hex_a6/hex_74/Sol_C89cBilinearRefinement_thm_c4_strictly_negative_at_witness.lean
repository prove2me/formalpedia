-- Prove2me | solution 1 for C89cBilinearRefinement.thm_c4_strictly_negative_at_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:33:14.525143+00:00
-- url     : https://prove2.me/submissions/23b0d10b-79c8-4877-9ccd-40e3bbbad5e2

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution : c4_hom 2339 3263 < 0 := by
  decide
