-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.germ_rate_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:15:45.647169+00:00
-- url     : https://prove2.me/submissions/340362d4-a315-4143-bba6-2246d3111c11

import Definitions.hex_08.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateTopBound
import Definitions.hex_c3.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateLowerBound
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Theorems.hex_3f.hex_b8.Thm_Formalism_FourierDecayAlt_P_germ_rate_bound_of_split
import Theorems.hex_57.hex_4c.Thm_Formalism_FourierDecayAlt_P_germ_rate_lower_bound
import Theorems.hex_36.hex_ca.Thm_Formalism_FourierDecayAlt_P_germ_rate_top_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.GermFibreKernels.GermRateB :=
  Formalism.FourierDecayAlt.P.germ_rate_bound_of_split Formalism.FourierDecayAlt.P.germ_rate_lower_bound Formalism.FourierDecayAlt.P.germ_rate_top_bound
end Formalism.FourierDecayAlt.P
