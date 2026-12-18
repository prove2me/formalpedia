-- Prove2me | solution 2 for YuHalf.yuHalfFullBoundedEq
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T00:16:33.591403+00:00
-- url     : https://prove2.me/submissions/eb8ca408-18a9-4fd8-9cce-fec468075e8b

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_a0.hex_76.Def_YuHalf_HeadlineFull

/-- The equality-case statement, already proved, with no sorry, in the published platform card
`Definitions.Def_YuHalf_HeadlineFull` (upstream `browse/YuHalf/Headline.lean`: the reducer
`fullBoundedEq_of_pos` applied to `YuHalf.Bridge.highRho_boolean_pos`).  This theorem card
re-exports that fact so that importers inherit a narrow closure. -/
theorem solution : YuHalf.Spec.YuHalfFullBoundedEq := YuHalf.yuHalfFullBoundedEq
