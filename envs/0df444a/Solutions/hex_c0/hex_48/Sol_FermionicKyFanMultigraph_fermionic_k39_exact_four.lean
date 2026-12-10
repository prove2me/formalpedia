-- Prove2me | solution 1 for FermionicKyFanMultigraph.fermionic_k39_exact_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:42:09.095366+00:00
-- url     : https://prove2.me/submissions/a9b3e604-cb15-4dce-856d-0930894871a6

import Mathlib.Tactic

theorem solution :
    4 * 3 * 3 + 28 * 3 + 1 = 11 * 11 ∧ (2 * 3 - 1 + 11) = 4 * 4 := by
  decide
