-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_skeleton_third_form_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T08:00:29.375974+00:00
-- url     : https://prove2.me/submissions/58c9b7d3-4435-4562-8c19-cd4d876e4418

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_7f.hex_7a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_inputs_from_pieri_holds
import Theorems.hex_70.hex_5d.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_skeleton_literal_holds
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

theorem solution : LemmaDSkeleton3 := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL xi lam l e i' hl hunit h3
  exact depth_skeleton_literal_holds O K V P q S B n w lam2 DelL _ xi lam l e i' hl hunit
    (inputs_from_pieri_holds O K V P q S B n w lam2 DelL xi lam (l : O) e i' h3)

