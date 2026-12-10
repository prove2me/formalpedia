-- Prove2me | solution 1 for FermionicKyFanMultigraph.regime2_a1_fails
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:41:50.627624+00:00
-- url     : https://prove2.me/submissions/2ba65399-f2dd-4fc1-b573-68689cb819b7

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r : Int) (hr : 3 ≤ r) :
    1 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) < 0 := by
  have hid : 1 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1)
      = - ((r - 3) * (5 * r + 5) + 12) := by grind
  rw [hid]
  have h1 : 0 ≤ (r - 3) * (5 * r + 5) := Int.mul_nonneg (by omega) (by omega)
  omega
