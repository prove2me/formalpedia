-- Prove2me | solution 1 for FermionicKyFanMultigraph.fermionic_resultant_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:40:44.036653+00:00
-- url     : https://prove2.me/submissions/6cd710f2-a309-466f-8e0d-46cffd0596f8

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (a : Int) :
    49 * (4 * a * a + 28 * a + 1) - (14 * a + 25) * (14 * a + 25) = 96 * (7 * a - 6) := by
  grind
