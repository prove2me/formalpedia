-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.onModule_commute_unitSecond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:18:10.734805+00:00
-- url     : https://prove2.me/submissions/2ae26654-58b9-4aa3-8c3d-4fa927a2cfcd

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_f9.hex_49.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_apply
import Theorems.hex_c4.hex_e0.Thm_Formalism_CohomologicalDescent_Symmetrization_unitOnTensor_apply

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (T : Module.End k M) (j : Fin n) (a b : R) :
    Commute (onM k T : Module.End k (Tens R P M n)) (unitY k j a b) := by
  refine LinearMap.ext fun z => funext fun g => ?_
  simp only [Module.End.mul_apply, unitOnTensor_apply, onModule_apply]
  split_ifs <;> simp
end Formalism.CohomologicalDescent.Symmetrization
