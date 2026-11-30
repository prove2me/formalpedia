-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.limit_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:48:11.867304+00:00
-- url     : https://prove2.me/submissions/47f0169c-6508-4aac-8bcd-99b0d9e6f666

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_8c.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftBound
import Definitions.hex_79.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeOfProdLinearLe
import Definitions.hex_70.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedL2BoundedMul
import Definitions.hex_61.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cauchy
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Theorems.hex_af.hex_9a.Thm_Formalism_FourierDecayAlt_P_LEx2_limitA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.LE.LimitA :=
  Formalism.FourierDecayAlt.P.LEx2.limitA
end Formalism.FourierDecayAlt.P
