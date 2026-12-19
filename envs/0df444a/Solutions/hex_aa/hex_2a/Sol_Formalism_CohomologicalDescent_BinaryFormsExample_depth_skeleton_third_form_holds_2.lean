-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_skeleton_third_form_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:00:42.658051+00:00
-- url     : https://prove2.me/submissions/93448a08-507a-4a2b-9296-9a5266710b86

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_70.hex_5d.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_skeleton_literal_holds
import Theorems.hex_7f.hex_7a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_inputs_from_pieri_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : LemmaDSkeleton3 := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL xi lam l e i' hl hO H
  exact depth_skeleton_literal_holds O K V P q S B n w lam2 DelL _ xi lam l e i' hl hO
    (inputs_from_pieri_holds O K V P q S B n w lam2 DelL xi lam (l : O) e i' H)
end Formalism.CohomologicalDescent.BinaryFormsExample
