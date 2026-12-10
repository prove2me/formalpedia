-- Prove2me | solution 1 for FermionicKyFanMultigraph.regime2_a2_holds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:42:02.085301+00:00
-- url     : https://prove2.me/submissions/c7b67417-95e5-4b91-bbbd-2cbe8e1160ee

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r : Int) (hr1 : 3 ≤ r) (hr2 : r ≤ 7) :
    0 < 2 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) := by
  have hid : 2 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1)
      = 2 * r * (7 - r) + 4 := by grind
  rw [hid]
  have h1 : 0 ≤ 2 * r * (7 - r) := Int.mul_nonneg (by omega) (by omega)
  omega
