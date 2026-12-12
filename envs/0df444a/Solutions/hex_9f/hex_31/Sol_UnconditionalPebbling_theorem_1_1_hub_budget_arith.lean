-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_1_hub_budget_arith
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:59:53.15966+00:00
-- url     : https://prove2.me/submissions/a65069bc-644a-4d37-a118-7dac3d0b3931

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (m r c0 c_h' tot s_rem : Nat)
    (htot : m + 2 ≤ tot) (hgap : s_rem + 2 * r ≤ m)
    (hacc : 2 * c_h' = tot + c0 - s_rem) :
    r + 1 ≤ c_h' := by
  omega
