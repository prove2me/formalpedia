-- Prove2me | solution 2 for MatroidHStarCore.binom_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:34:10.017513+00:00
-- url     : https://prove2.me/submissions/450c8f3b-69d1-4a25-930f-d283e8d844db

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution : ∀ (m j : Nat), m < j → binom m j = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => by omega
  | m + 1, j + 1, h => by
    simp [binom, solution m j (by omega), solution m (j + 1) (by omega)]
