-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.levi_curve
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:05:25.286476+00:00
-- url     : https://prove2.me/submissions/f67ed707-9901-4cf0-92b1-822a5a13006b

import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_3e.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoApply
import Definitions.hex_8b.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
import Definitions.hex_17.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPartLevi
import Theorems.hex_59.hex_cb.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_curveLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
theorem solution : Formalism.FourierDecayAlt.P.WirtingerOperators.CurveLevi := by
  exact Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.curveLevi
