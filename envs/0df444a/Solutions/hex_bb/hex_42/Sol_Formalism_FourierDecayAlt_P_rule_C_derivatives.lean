-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.rule_C_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:31:51.17529+00:00
-- url     : https://prove2.me/submissions/1184df73-db07-4427-8737-18cf7d58d619

import Definitions.hex_0f.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CCRuleC
import Definitions.hex_99.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleCDerivatives
import Theorems.hex_a3.hex_20.Thm_cCRuleC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.C2.RuleC :=
  cCRuleC
end Formalism.FourierDecayAlt.P
