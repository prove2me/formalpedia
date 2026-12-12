-- Prove2me | solution 2 for AbelianRamsey.local_deviation_1100_kills
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:26:43.864861+00:00
-- url     : https://prove2.me/submissions/25c086c0-c185-46db-bf96-8e5ba195ea70

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution :
    hasAp3List [0, 0, 1, 1, 0, 1] = true ∧
    hasAp3List [1, 1, 0, 0, 1, 0] = true ∧
    (∀ b : Bool, hasAp3List [1, 1, 0, 0, 1, 1, 0, 0, 0, if b then 1 else 0] = true) ∧
    (∀ b : Bool, hasAp3List [0, 0, 1, 1, 0, 0, 1, 1, 1, if b then 1 else 0] = true) := by
  decide
