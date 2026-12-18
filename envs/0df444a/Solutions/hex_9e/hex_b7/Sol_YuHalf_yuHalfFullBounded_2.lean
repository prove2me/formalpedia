-- Prove2me | solution 2 for YuHalf.yuHalfFullBounded
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-18T00:16:33.083457+00:00
-- url     : https://prove2.me/submissions/54922fee-9343-4084-bf0d-eda51f76ff8a

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_a0.hex_76.Def_YuHalf_HeadlineFull

/-- The full bounded statement is already proved, with no sorry, in the published platform
card `Definitions.Def_YuHalf_HeadlineFull` (upstream `browse/YuHalf/Headline.lean`: the
reducer `fullBounded_of_pos` applied to `YuHalf.Bridge.highRho_boolean_pos`).  This theorem
card re-exports that fact so that importers inherit a narrow closure instead of the wide
closure of the definition card. -/
theorem solution : YuHalf.Spec.YuHalfFullBounded := YuHalf.yuHalfFullBounded
