-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.rule_A2_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:50:07.227512+00:00
-- url     : https://prove2.me/submissions/af9db441-73ac-4e40-8354-d8697f5d1bd2

import Definitions.hex_66.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeRulesA1
import Definitions.hex_a9.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExponentWordRecursion
import Theorems.hex_e3.hex_96.Thm_Formalism_FourierDecayAlt_P_ListSumInequalities_rule_A2_of_word_expansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : C2.SmoothClassInFiniteOrder := by
  exact ListSumInequalities.rule_A2_of_word_expansion
end Formalism.FourierDecayAlt.P
