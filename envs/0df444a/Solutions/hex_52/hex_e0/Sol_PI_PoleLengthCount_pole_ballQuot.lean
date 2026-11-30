-- Prove2me | solution 1 for PI.PoleLengthCount.pole_ballQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:17:58.435959+00:00
-- url     : https://prove2.me/submissions/ccd0729d-6862-4fc2-8c10-01ec38581b01

import Definitions.hex_0a.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiBallFromAlt
import Definitions.hex_06.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BallQuotLen
import Definitions.hex_66.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_BallQuot
import Theorems.hex_dd.hex_17.Thm_ball_quotient_length


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.PoleLengthCount
namespace PI.PoleLengthCount
theorem _root_.solution : BallQuot := ball_quotient_length
end PI.PoleLengthCount
