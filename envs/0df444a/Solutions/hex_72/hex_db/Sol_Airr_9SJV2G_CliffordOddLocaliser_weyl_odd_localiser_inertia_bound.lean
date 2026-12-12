-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.weyl_odd_localiser_inertia_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:38:08.578899+00:00
-- url     : https://prove2.me/submissions/fd5cd6c0-4699-48b9-bb41-d3c6bb1113c6

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (p q n nnS : Nat)
    (hpq : p + q = n)
    (hnn : nnS ≤ n)
    (hweyl : (n : Int) - (nnS : Int) ≥ (p : Int) - (q : Int)) :
    (p : Int) - (q : Int) - (((n : Int) - (nnS : Int)) - (nnS : Int)) ≤ 2 * (min p q : Int) := by
  omega
