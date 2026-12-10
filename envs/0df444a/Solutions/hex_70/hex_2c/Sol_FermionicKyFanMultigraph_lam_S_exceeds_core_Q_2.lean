-- Prove2me | solution 2 for FermionicKyFanMultigraph.lam_S_exceeds_core_Q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:43:25.885619+00:00
-- url     : https://prove2.me/submissions/1135ee29-8a7f-4f30-9bb5-1ce0bbad1899

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r a : Int) :
    let z := r * (r * a + r - 1)
    z * z - r * (r * a - 1) * z - 2 * a * r * r * r * r
    = - r * r * r * ((a - 1) * r + 1) := by
  grind
