-- Prove2me | solution 2 for FermionicKyFanMultigraph.r3_k51_exact_nine_halves
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:43:59.867422+00:00
-- url     : https://prove2.me/submissions/5af794fc-73a6-4aea-8ff6-3786ffa6796a

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution :
    (3 * 2 - 1) * (3 * 2 - 1) + 8 * 2 * 3 * 3 = 13 * 13 ∧ 2 * (5 + 13) = 4 * 9 := by
  decide
