-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.inputs_from_pieri_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:35:51.287584+00:00
-- url     : https://prove2.me/submissions/314d430f-2e7a-4e32-93de-ae779d94cd87

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_8d.hex_bd.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_space_eigen_holds
import Theorems.hex_bf.hex_68.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_decomposition_holds
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations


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
theorem _root_.solution : InputsFromPieri := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL xi lam l e i' H
  exact ⟨H.scalar, H.le_w, H.contra, H.generated, H.nondeg, H.stable,
    fun τ _ a z hz => path_space_eigen_holds K P S.W q S.EW (generators_satisfy_gl_relations S) n lam2 τ a z hz,
    path_decomposition_holds K P S.W q S.EW n _ lam2 H.pieri H.columns, H.dominant, H.expL⟩
end Formalism.CohomologicalDescent.BinaryFormsExample
