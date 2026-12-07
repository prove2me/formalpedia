-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.permTensor_eq_permSecond_mul_permFirst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:28.846414+00:00
-- url     : https://prove2.me/submissions/eab8c2db-1de3-48ea-a87b-1106b106b706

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
theorem solution (σ : Equiv.Perm (Fin n)) :
    (perm k σ : Module.End k (Tens R P M n)) = permY k σ * permX k σ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
