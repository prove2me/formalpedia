-- Prove2me | solution 1 for FunctionalBatchCodes.T13_f4_nonzero_scalar_splitting
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:17:33.566948+00:00
-- url     : https://prove2.me/submissions/4056f305-a221-4c36-b8e4-8d4d7216c528

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    ∀ target : Fin 4, ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ f4Add a b = target := by
  decide
