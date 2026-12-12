-- Prove2me | solution 1 for NonlinearChoiDegreeD.witt_isotropic_nonattainment_rank
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:17:47.186202+00:00
-- url     : https://prove2.me/submissions/b5c4c0ec-17ab-44f3-8a45-fe6de3e2dd82

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (n k s dU : Nat)
    (hn : n ≥ 1)
    (hk : k ≤ 2 * n - 1)
    (hs : s ≤ k)
    (hwitt : 2 * dU ≤ s) :
    dU < n := by
  omega
