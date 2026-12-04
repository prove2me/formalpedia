-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.qQDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:08:18.25048+00:00
-- url     : https://prove2.me/submissions/7116ce75-3030-4316-8131-c09184a83a46

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_81.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx1_levNab
import Theorems.hex_55.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx1_levNabs
import Theorems.hex_87.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_levFns
import Theorems.hex_a8.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx1_starGens
import Theorems.hex_5a.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx1_sSScalar
import Theorems.hex_da.hex_06.Thm_Formalism_FourierDecayAlt_P_MAx1_sSShift
import Theorems.hex_3e.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_sSNorm
import Theorems.hex_eb.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx1_sSMixed
import Theorems.hex_81.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx1_nabSS
import Theorems.hex_b6.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx1_curvature
import Theorems.hex_0d.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx1_qQNormal
import Theorems.hex_fe.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_qQDet_of
import Theorems.hex_8c.hex_b5.Thm_Formalism_FourierDecayAlt_P_Mx2_levFns
import Theorems.hex_01.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx2_levNab
import Theorems.hex_48.hex_94.Thm_Formalism_FourierDecayAlt_P_Mx2_levNabs
import Theorems.hex_b0.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx7_qQDet_of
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
theorem _root_.solution : QQDet :=
  D7.qQDet_of sSScalar sSShift rho_raise levFns levNab levNabs starGens nabSS sSNorm sSMixed curvature qQNormal
end Formalism.FourierDecayAlt.P.MAx1
