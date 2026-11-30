-- Prove2me | solution 1 for Formalism.CyclotomicNorms.substitutionAdaptive
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:14:32.897015+00:00
-- url     : https://prove2.me/submissions/c0e5fbb9-6311-4b0a-9f65-f398331515a5

import Definitions.hex_1e.hex_97.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_AdaptiveSubstitutionBound
import Definitions.hex_32.hex_32.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_LowDegreePowerSeries
import Definitions.hex_16.hex_60.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_TwoMulNumDerangementsLeFactorial
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_9e.hex_1f.Def_Formalism_CyclotomicNorms_SubstitutionAdaptive
import Theorems.hex_2b.hex_a9.Thm_Formalism_CyclotomicNorms_adaptive_substitution_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CyclotomicNorms
namespace Formalism.CyclotomicNorms
theorem _root_.solution : SubstitutionAdaptive := adaptive_substitution_bound
end Formalism.CyclotomicNorms
