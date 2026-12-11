-- Prove2me | solution 2 for FunctionalBatchCodes.T13_f4_nonzero_scalar_splitting
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:17:40.017294+00:00
-- url     : https://prove2.me/submissions/5ebe9483-59d9-4bb7-aef5-56b4d6e68cc6

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    ∀ target : Fin 4, ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ f4Add a b = target := by
  decide
