-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.sum_unitSecond_products_eq_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:01:07.100124+00:00
-- url     : https://prove2.me/submissions/2057aa06-e47b-4c4d-bf1b-4d00e5a3253c

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_95.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_apply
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
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {i j : Fin n} (h : i ≠ j) :
    ∑ b, ∑ b', unitY k i b b' * unitY k j b' b = (permY k (Equiv.swap i j) : Module.End k (Tens R P M n)) := by
  refine LinearMap.ext fun z => funext fun g => ?_
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, unitOnTensor_apply,
    permSecond_apply, Function.update_of_ne h.symm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  funext s
  by_cases hs : s = j
  · subst hs; simp [Equiv.swap_apply_right]
  · by_cases hi : s = i
    · subst hi; simp [Function.update_of_ne hs, Equiv.swap_apply_left]
    · simp [Function.update_of_ne hs, Function.update_of_ne hi, Equiv.swap_apply_of_ne_of_ne hi hs]
end Formalism.CohomologicalDescent.Symmetrization
