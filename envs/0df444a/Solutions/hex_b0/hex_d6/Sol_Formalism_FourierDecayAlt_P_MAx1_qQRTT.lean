-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.qQRTT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:20:56.887576+00:00
-- url     : https://prove2.me/submissions/8260a96f-3ae3-4db9-a330-6bf338835d3c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_58.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx1_qQRTTEntries
import Theorems.hex_8b.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx1_qQRTTOfEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : QQRTT := qQRTTOfEntries qQRTTEntries
end Formalism.FourierDecayAlt.P.MAx1
