-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_9_refuted
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T12:54:59.413604+00:00
-- url     : https://prove2.me/submissions/8f0a231a-f7a0-4f95-b582-0ec5c1786685

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_9a.hex_42.Thm_Kyprianou_Ch10_Bridges_originalTotalProgenyAtZeroCounterexample

set_option autoImplicit false
open Kyprianou.Ch10

/-- The faithful Corollary 10.9 is refuted, not proved.  The proposition
`Kyprianou.Ch10.StageD1Certificates.certCorollary10_9` is exactly the
proposition of the faithful card
`Kyprianou.Ch10.Draft.result_10_9`, and the Proved donor
`Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample`
states its negation.  No new mathematics. -/
theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 := by
  exact Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample
