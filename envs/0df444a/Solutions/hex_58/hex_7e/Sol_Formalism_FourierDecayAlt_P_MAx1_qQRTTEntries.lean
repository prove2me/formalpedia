-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.qQRTTEntries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:08:25.153651+00:00
-- url     : https://prove2.me/submissions/20b7292a-2bea-4f8c-bde2-fbe5094c3b2c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_3e.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_sSNorm
import Theorems.hex_75.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx1_sSComm
import Theorems.hex_eb.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx1_sSMixed
import Theorems.hex_81.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx1_nabSS
import Theorems.hex_b6.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx1_curvature
import Theorems.hex_d8.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_entries_of
import Theorems.hex_b1.hex_9e.Thm_Formalism_FourierDecayAlt_P_Mx6_entries_of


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
theorem _root_.solution : QQRTTEntries := ModelAlgebraRelations.entries_of sSNorm sSComm sSMixed nabSS curvature
end Formalism.FourierDecayAlt.P.MAx1
