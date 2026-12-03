-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.qQRTTOfEntries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:21:52.579493+00:00
-- url     : https://prove2.me/submissions/e2593d1b-274b-4627-b8fa-5ef3379485a4

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_14.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_ofEntries
import Theorems.hex_41.hex_fa.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_ofEntries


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
theorem _root_.solution : QQRTTOfEntries := ModelAlgebraRelations.PC.ofEntries
end Formalism.FourierDecayAlt.P.MAx1
