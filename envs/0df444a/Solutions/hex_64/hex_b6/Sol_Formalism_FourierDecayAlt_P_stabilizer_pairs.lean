-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.stabilizer_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:21:20.057554+00:00
-- url     : https://prove2.me/submissions/e7baf881-a46e-4a61-95bc-1790a3157515

import Definitions.hex_d6.hex_15.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StabPairs
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Theorems.hex_ed.hex_b8.Thm_stabPairs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C2.CurvatureConditionOneClauseThree :=
  stabPairs
end Formalism.FourierDecayAlt.P
