-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.mixedCasimir_apply_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:11:06.602661+00:00
-- url     : https://prove2.me/submissions/11e46d61-c943-4ffd-83e9-c7cf4fcacd19

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_5d.hex_21.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_apply_eval
import Theorems.hex_66.hex_40.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_apply_formula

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
theorem _root_.solution [Fintype R] (EM : R → R → Module.End k M) (j : Fin n) (z : Tens R P M n)
    (g : Fin n → R × P) :
    Om k EM j z g = ∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2))) := by
  unfold Om
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, unitSecond_apply_formula,
    onModule_apply_eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_ite_eq]
  simp
end Formalism.CohomologicalDescent.Symmetrization
