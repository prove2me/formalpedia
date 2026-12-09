-- Prove2me | solution 2 for ProportionalBipartite.kaa_lower_bound_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:47:25.273306+00:00
-- url     : https://prove2.me/submissions/0c41ec48-d2de-4899-b001-901bc1913e1f

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (a : Nat) (ha : 2 ≤ a) :
    ¬ (a - 1 ≤ a - 2) := by
  omega
