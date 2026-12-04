-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.xi_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:55:18.295978+00:00
-- url     : https://prove2.me/submissions/83868553-2176-4948-aa31-3aca7a2e0a1a

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_21.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointEntryContDiffOn
import Theorems.hex_56.hex_a1.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_xiCoef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : WirtingerOperators.XiCoef := WirtingerOperators.XiPf.xiCoef
end Formalism.FourierDecayAlt.P
