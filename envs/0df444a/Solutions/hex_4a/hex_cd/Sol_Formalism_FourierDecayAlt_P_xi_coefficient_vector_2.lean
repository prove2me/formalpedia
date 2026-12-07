-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.xi_coefficient_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:42:46.441235+00:00
-- url     : https://prove2.me/submissions/653d7bdb-7e4d-4a1c-ac21-42e1ab4299f8

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_21.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelPointEntryContDiffOn
import Theorems.hex_f1.hex_bb.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_XiPf_xiCoefV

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
theorem _root_.solution : WirtingerOperators.XiCoefV := WirtingerOperators.XiPf.xiCoefV
end Formalism.FourierDecayAlt.P
