-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P5.thmPActualOfAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:32:56.319603+00:00
-- url     : https://prove2.me/submissions/03589060-9985-4328-a6f8-fd0d09314e9c

import Definitions.hex_b0.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfIsHaarOn
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_15.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualOfAnalytic
import Theorems.hex_97.hex_f7.Thm_Formalism_FourierDecayAlt_P5_thmPActualOfE
import Theorems.hex_e0.hex_ad.Thm_Formalism_FourierDecayAlt_P_actual_zeta_smooth_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution (hE : HerAnalyticEAll) : ThmPActual :=
  thmPActualOfE Formalism.FourierDecayAlt.P.actual_zeta_smooth_alt hE
end Formalism.FourierDecayAlt.P5
