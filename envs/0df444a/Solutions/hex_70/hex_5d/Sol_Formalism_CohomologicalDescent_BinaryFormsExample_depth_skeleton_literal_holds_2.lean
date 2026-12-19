-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_skeleton_literal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T06:59:22.056009+00:00
-- url     : https://prove2.me/submissions/b01c46a5-5f39-4dfa-9bfa-1f4b340fc7bd

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_b7.hex_08.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_skeleton_valuation_holds
import Theorems.hex_0d.hex_38.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_of_weight_holds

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
theorem _root_.solution : LemmaDSkeleton2Lit := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL Mt xi lam l e i' hl hO H ν hsum hν v hv hvν
  have hr := depth_of_weight_holds K V P (Fin q) S w n H.scalar H.generated ν v hvν hsum
  have h := depth_skeleton_valuation_holds O K V P q S B n w lam2 DelL Mt xi lam l e i' hl hO H ν hν v hv hr hvν
  exact ⟨Submodule.mem_iSup_of_mem n h, by rw [← algebraMap_smul K]; exact (S.wt ν).smul_mem _ hvν⟩
end Formalism.CohomologicalDescent.BinaryFormsExample
