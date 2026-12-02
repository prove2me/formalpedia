-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.inputs_from_pieri_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:58:44.957535+00:00
-- url     : https://prove2.me/submissions/30321340-ed17-4451-8da0-d56ceb5a1fd0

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

theorem solution : InputsFromPieri := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL xi lam l e i' h3
  exact ⟨h3.scalar, h3.le_w, h3.contra, h3.generated, h3.nondeg, h3.stable,
    fun τ _ a z hz => path_space_eigen_holds K P S.W q S.EW
      (Symmetrization.generators_satisfy_gl_relations S) n lam2 τ a z hz,
    path_decomposition_holds K P S.W q S.EW n (Fintype.card P) lam2 h3.pieri h3.columns,
    h3.dominant, h3.expL⟩

