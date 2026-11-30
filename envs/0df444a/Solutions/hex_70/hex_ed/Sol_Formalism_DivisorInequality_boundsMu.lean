-- Prove2me | solution 1 for Formalism.DivisorInequality.boundsMu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T03:54:06.750475+00:00
-- url     : https://prove2.me/submissions/7ac7eb16-430d-44b9-842d-42f7293e0813

import Mathlib
import Definitions.hex_89.hex_36.Def_Formalism_DivisorInequality_DivisorInequalityProofs_BaseLevelBoundsWithCovolumeHolds
import Definitions.hex_c1.hex_14.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_YoungDiagramTopExact
import Definitions.hex_72.hex_d7.Def_Formalism_DivisorInequality_BaseLevelBoundsWithCovolume
import Theorems.hex_07.hex_50.Thm_Formalism_DivisorInequality_slope_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.DivisorInequality
namespace Formalism.DivisorInequality
theorem _root_.solution : BoundsMu := slope_bounds
end Formalism.DivisorInequality
