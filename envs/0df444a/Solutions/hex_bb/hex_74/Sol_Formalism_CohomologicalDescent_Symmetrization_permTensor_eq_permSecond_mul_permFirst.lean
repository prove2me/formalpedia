-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.permTensor_eq_permSecond_mul_permFirst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:52.122059+00:00
-- url     : https://prove2.me/submissions/ec5867d9-5d3f-4f38-9d1a-f5a12a03b34a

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (σ : Equiv.Perm (Fin n)) :
    (perm k σ : Module.End k (Tens R P M n)) = permY k σ * permX k σ :=
  LinearMap.ext fun _ => funext fun _ => rfl
end Formalism.CohomologicalDescent.Symmetrization
