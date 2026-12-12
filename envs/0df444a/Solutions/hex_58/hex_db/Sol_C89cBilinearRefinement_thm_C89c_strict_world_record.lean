-- Prove2me | solution 1 for C89cBilinearRefinement.thm_C89c_strict_world_record
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:33:25.846609+00:00
-- url     : https://prove2.me/submissions/f535cdb4-53e8-463b-b62c-7dbad6c3f3bc

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    C89c_new_num * 1000000000000 * 2 ^ 14 < 740687762936 * C89c_new_den ∧
    740698319065 * C89c_jac_den < C89c_jac_num * 1000000000000 * 2 ^ 14 ∧
    C89c_new_num * C89c_jac_den < C89c_jac_num * C89c_new_den := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
