-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.perm_sum_over_perms_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:42.486406+00:00
-- url     : https://prove2.me/submissions/b42eb3c3-046d-48d2-b084-f942f7cedbca

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_8a.hex_26.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_apply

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
    (z : Tens R P M n) (τ : Equiv.Perm (Fin n)) :
    perm k τ (∑ σ : Equiv.Perm (Fin n), perm k σ z) = ∑ σ : Equiv.Perm (Fin n), perm k σ z := by
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  funext g
  simp [permOnTensor_apply, Function.comp_assoc, Equiv.Perm.coe_mul]
end Formalism.CohomologicalDescent.Symmetrization
