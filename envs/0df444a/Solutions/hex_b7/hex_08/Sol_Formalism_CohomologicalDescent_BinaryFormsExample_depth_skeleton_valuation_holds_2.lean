-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_skeleton_valuation_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:32.674895+00:00
-- url     : https://prove2.me/submissions/1cdde2d7-1b10-47f4-9086-1b8c0ccf6551

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_06.hex_1d.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_valuation_unit_holds
import Theorems.hex_9b.hex_eb.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_skeleton_second_form_holds
import Theorems.hex_d6.hex_e7.Thm_Formalism_CohomologicalDescent_LD_d_n_ne_zero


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
theorem _root_.solution : LemmaDSkeleton2Val := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL Mt xi lam l e i' hl hO H ν hν v hv hvr hvν
  obtain ⟨η, hη, hD⟩ := valuation_unit_holds O l hl hO _ (LD.d_n_ne_zero (Fintype.card P) w n q lam2)
  exact (depth_skeleton_second_form_holds O K V P q S B n w lam2 DelL Mt xi lam (l : O) e i' H ν hν v hv hvr hvν).2 _ η hη hD
end Formalism.CohomologicalDescent.BinaryFormsExample
