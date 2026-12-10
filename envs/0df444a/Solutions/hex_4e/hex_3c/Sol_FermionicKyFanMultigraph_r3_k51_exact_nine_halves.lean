-- Prove2me | solution 1 for FermionicKyFanMultigraph.r3_k51_exact_nine_halves
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:41:47.906557+00:00
-- url     : https://prove2.me/submissions/e5ed3f33-79bf-4008-a388-e83bf8d7056c

import Mathlib.Tactic

theorem solution :
    (3 * 2 - 1) * (3 * 2 - 1) + 8 * 2 * 3 * 3 = 13 * 13 ∧ 2 * (5 + 13) = 4 * 9 := by
  decide
