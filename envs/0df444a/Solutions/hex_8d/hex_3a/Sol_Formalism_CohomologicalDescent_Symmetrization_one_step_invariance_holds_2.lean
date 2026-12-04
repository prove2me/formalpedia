-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.one_step_invariance_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:59:52.393154+00:00
-- url     : https://prove2.me/submissions/91153164-ce73-48f5-882c-17fa5dff3781

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_4c.hex_5d.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_symMap_eq_one_level_down
import Theorems.hex_6e.hex_8a.Thm_Formalism_CohomologicalDescent_Symmetrization_raisingRemainder_of_perm_invariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : OneStepInv := by
  intro k V P R _ _ _ _ _ _ _ S n v z hz
  rw [raising_symMap_eq_one_level_down, raisingRemainder_of_perm_invariant S n v z hz, map_nsmul]
end Formalism.CohomologicalDescent.Symmetrization
