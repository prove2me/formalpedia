-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.lower_left_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:54:38.59825+00:00
-- url     : https://prove2.me/submissions/d43c1918-9d92-4429-9c1d-738521d4d2eb

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_81.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx1_levNab
import Theorems.hex_87.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_levFns
import Theorems.hex_5a.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx1_sSScalar
import Theorems.hex_da.hex_06.Thm_Formalism_FourierDecayAlt_P_MAx1_sSShift
import Theorems.hex_75.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx1_sSComm
import Theorems.hex_81.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx1_nabSS
import Theorems.hex_92.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lower_left_commute_of_laws
import Theorems.hex_8c.hex_b5.Thm_Formalism_FourierDecayAlt_P_Mx2_levFns
import Theorems.hex_01.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx2_levNab
import Theorems.hex_2c.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx7_lower_left_commute_of_laws
import Theorems.hex_90.hex_79.Thm_Formalism_FourierDecayAlt_P_rho_raise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : T21Commute :=
  D7.lower_left_commute_of_laws sSScalar sSShift sSComm nabSS levNab levFns rho_raise
end Formalism.FourierDecayAlt.P.MAx1
