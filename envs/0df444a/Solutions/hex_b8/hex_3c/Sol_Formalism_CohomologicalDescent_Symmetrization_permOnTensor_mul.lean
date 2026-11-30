-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.permOnTensor_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:01:04.840933+00:00
-- url     : https://prove2.me/submissions/9e9a5c4f-6d95-4c4e-ab73-ff7bda81257b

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
theorem _root_.solution (σ τ : Equiv.Perm (Fin n)) :
    (permY k (σ * τ) : Module.End k (Tens R P M n)) = permY k σ * permY k τ :=
  LinearMap.ext fun _ => funext fun _ => rfl
end Formalism.CohomologicalDescent.Symmetrization
