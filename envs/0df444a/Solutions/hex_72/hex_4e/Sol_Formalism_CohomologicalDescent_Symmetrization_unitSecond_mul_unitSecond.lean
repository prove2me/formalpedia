-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.unitSecond_mul_unitSecond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:32.772302+00:00
-- url     : https://prove2.me/submissions/b87158ae-bb81-47b4-b3f9-e1b01c12e7d2

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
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
theorem _root_.solution (j : Fin n) (a b c d : R) :
    (unitY k j a b * unitY k j c d : Module.End k (Tens R P M n)) = if b = c then unitY k j a d else 0 := by
  refine LinearMap.ext fun z => funext fun g => ?_
  simp only [Module.End.mul_apply, unitOnTensor_apply, Function.update_self, Function.update_idem]
  by_cases h : b = c
  · simp only [h, if_true, unitOnTensor_apply]
  · simp [h]
end Formalism.CohomologicalDescent.Symmetrization
