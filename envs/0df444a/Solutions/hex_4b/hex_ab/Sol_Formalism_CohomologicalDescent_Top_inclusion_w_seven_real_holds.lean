-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Top.inclusion_w_seven_real_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T07:14:20.909625+00:00
-- url     : https://prove2.me/submissions/816aaf62-361f-4d23-9909-dc14906244b4

import Definitions.hex_78.hex_72.Def_Formalism_PieriBlockIdeals_StatementTop
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_d4.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimeCount
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Theorems.hex_a4.hex_52.Thm_Formalism_CohomologicalDescent_Down7_inclusion_w_seven_real_holds
import Theorems.hex_f1.hex_ab.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_inclusion_w_seven_real_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Top
namespace Formalism.CohomologicalDescent.Top
theorem _root_.solution : HidaLatticeInclusionAtCoarseWeightBound := Formalism.CohomologicalDescent.Down7.inclusion_w_seven_real_holds
end Formalism.CohomologicalDescent.Top
