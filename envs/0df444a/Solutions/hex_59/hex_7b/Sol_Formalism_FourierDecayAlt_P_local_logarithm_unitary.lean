-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.local_logarithm_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:24:01.321661+00:00
-- url     : https://prove2.me/submissions/80ff4473-411c-4b10-bd87-a3da72e1f6ba

import Definitions.hex_e4.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionUnitary
import Definitions.hex_99.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionOperator
import Theorems.hex_4f.hex_00.Thm_Formalism_FourierDecayAlt_P_RadicalReductionOperator_locLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : NFRadRedR.LocLog := RadicalReductionOperator.locLog
end Formalism.FourierDecayAlt.P
