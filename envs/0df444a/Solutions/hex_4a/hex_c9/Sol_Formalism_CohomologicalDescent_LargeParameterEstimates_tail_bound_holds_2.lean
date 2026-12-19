-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LargeParameterEstimates.tail_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T07:20:44.804694+00:00
-- url     : https://prove2.me/submissions/010d142e-bf8d-4906-9bb0-68f8a774f729

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_1c.hex_32.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_sum_of_small_terms_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution : TailInequalitySum := by
  intro P X' A T hH hR hB hT
  have h := sum_of_small_terms_bound P X' A T hH hR hB hT
  unfold totalBound
  nlinarith [h.1, h.2]
end Formalism.CohomologicalDescent.LargeParameterEstimates
