-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.permOnTensor_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:45:56.737898+00:00
-- url     : https://prove2.me/submissions/fcfa8aa2-a584-428a-adbd-9d1c1afed16a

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
theorem solution (σ τ : Equiv.Perm (Fin n)) :
    (permY k (σ * τ) : Module.End k (Tens R P M n)) = permY k σ * permY k τ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
