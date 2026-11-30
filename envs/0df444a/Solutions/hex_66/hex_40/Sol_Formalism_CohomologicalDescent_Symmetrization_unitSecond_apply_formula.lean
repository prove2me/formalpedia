-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.unitSecond_apply_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:23:47.646769+00:00
-- url     : https://prove2.me/submissions/21b68462-b9c7-4e47-8aa9-daa9e3579cd9

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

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
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (j : Fin n) (a b : R) (z : Tens R P M n) (g : Fin n → R × P) :
    unitY k j a b z g = if (g j).1 = a then z (Function.update g j (b, (g j).2)) else 0 := by
  unfold unitY
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl
end Formalism.CohomologicalDescent.Symmetrization
