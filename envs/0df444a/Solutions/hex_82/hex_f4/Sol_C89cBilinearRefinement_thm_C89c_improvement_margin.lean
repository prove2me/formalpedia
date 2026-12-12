-- Prove2me | solution 1 for C89cBilinearRefinement.thm_C89c_improvement_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:33:42.695124+00:00
-- url     : https://prove2.me/submissions/5aa052eb-741a-4258-a812-679f954f32a6

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    (C89c_jac_num * C89c_new_den - C89c_new_num * C89c_jac_den) * 2 ^ 14 * 100000
    > C89c_jac_den * C89c_new_den := by
  decide
