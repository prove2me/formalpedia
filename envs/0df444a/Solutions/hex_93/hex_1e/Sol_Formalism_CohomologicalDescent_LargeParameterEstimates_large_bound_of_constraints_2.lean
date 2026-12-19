-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LargeParameterEstimates.large_bound_of_constraints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:18:48.447407+00:00
-- url     : https://prove2.me/submissions/85f7c446-0856-418a-800c-961dbc495740

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_ca.hex_91.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_forty_eight_k_sq_t_sq_lt_b
import Theorems.hex_67.hex_63.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_twelve_k_t_mul_lt_b
import Theorems.hex_79.hex_94.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_double_length_bound_lt_width
import Theorems.hex_93.hex_d4.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_top_level_sum_le_two_b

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
theorem _root_.solution : LargeOfRows := by
  intro P X' A hH hR hB hw hbig
  exact ⟨hB.L_ge, forty_eight_k_sq_t_sq_lt_b hH hR hB, twelve_k_t_mul_lt_b hH hR hB, double_length_bound_lt_width hH hR hB hw hbig,
    top_level_sum_le_two_b hH hR hB⟩
end Formalism.CohomologicalDescent.LargeParameterEstimates
