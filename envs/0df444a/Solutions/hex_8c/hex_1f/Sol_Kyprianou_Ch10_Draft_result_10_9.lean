-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_9
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-11T05:24:16.951026+00:00
-- url     : https://prove2.me/submissions/e35540e4-d4f8-4ca5-a879-d717f4a3ea07

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_9a.hex_42.Thm_Kyprianou_Ch10_Bridges_originalTotalProgenyAtZeroCounterexample

set_option autoImplicit false

/-- DISPROOF of the card `Kyprianou.Ch10.Draft.result_10_9`
(`8c1f94f6-14d9-4ea5-903f-2c7afb03aa01`, TITLE "Corollary 10.9: The complete total-progeny
Laplace transform, including its zero-parameter boundary").

The card's proposition is
`Kyprianou.Ch10.StageD1Certificates.certCorollary10_9`
(defined at `local/Definitions/Def_Kyprianou_Ch10_Core04.lean:453-457`), the faithful
formalisation of Corollary 10.9.  Its negation is already Proved on the platform as the
donor card `Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample`
(`9a4261b0-85bf-5e0b-9e39-dd2845c28ae0`), published as the module
`Theorems.Thm_Kyprianou_Ch10_Bridges_originalTotalProgenyAtZeroCounterexample`
(mirror: `local/Theorems/Thm_Kyprianou_Ch10_Bridges_originalTotalProgenyAtZeroCounterexample.lean:17`,
whose published statement is literally
`¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_9`).

No new mathematics.  Alternative (equally valid) import:
`Theorems.Thm_Kyprianou_Ch10_Draft_result_10_9_refuted`, which exposes
`Kyprianou.Ch10.Draft.result_10_9_refuted`. -/
theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 := by
  exact Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample
