-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.corollary_u1_plain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:28:45.264472+00:00
-- url     : https://prove2.me/submissions/ec52910c-db05-4a5d-93d2-6d99db6ec619

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_41.hex_90.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UsCompose
import Definitions.hex_9d.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CutoffPlainAndSmoothed
import Definitions.hex_26.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UsCost
import Definitions.hex_a6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryU1Plain
import Theorems.hex_02.hex_7c.Thm_cutoff_plain_and_smoothed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.U.StarBoundOfCutoffOperator :=
  cutoff_plain_and_smoothed.1
end Formalism.FourierDecayAlt.P
