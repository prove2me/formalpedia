-- Prove2me | solution 1 for FermionicKyFanMultigraph.regime3_a2_fails
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:42:18.832706+00:00
-- url     : https://prove2.me/submissions/885e0d10-9325-4348-a55e-f8d6968f7630

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r : Int) (hr : 8 ≤ r) :
    2 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) < 0 := by
  have hid : 2 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1)
      = - (2 * r * (r - 7) - 4) := by grind
  rw [hid]
  have h1 : 2 * r * 1 ≤ 2 * r * (r - 7) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega
