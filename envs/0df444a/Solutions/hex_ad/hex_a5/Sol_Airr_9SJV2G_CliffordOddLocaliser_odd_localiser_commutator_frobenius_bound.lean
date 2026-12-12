-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_commutator_frobenius_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:39:03.878998+00:00
-- url     : https://prove2.me/submissions/9d384bd2-b670-463d-9e1a-f6284adbdb41

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (n k B S_rem_sq : Int)
    (hcs : (n - k) * S_rem_sq ≥ (2 * k * B) * (2 * k * B)) :
    (n - k) * (4 * k * B * B + S_rem_sq) ≥ 4 * k * n * B * B := by
  grind
