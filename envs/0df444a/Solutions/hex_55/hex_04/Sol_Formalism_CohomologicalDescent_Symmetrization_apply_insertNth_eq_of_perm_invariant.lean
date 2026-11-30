-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.apply_insertNth_eq_of_perm_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:40:32.443646+00:00
-- url     : https://prove2.me/submissions/9c49d004-7e7e-4f4e-9d29-bc9953d200de

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_a9.hex_ed.Thm_Formalism_CohomologicalDescent_Symmetrization_perm_tensor_apply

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
theorem _root_.solution (z : Tens R P M (n + 1)) (hz : ∀ σ, perm k σ z = z) (j j' : Fin (n + 1))
    (x : R × P) (g : Fin n → R × P) : z (j.insertNth x g) = z (j'.insertNth x g) := by
  have h : (j'.insertNth x g : Fin (n + 1) → R × P) ∘
      ((finSuccEquiv' j).trans (finSuccEquiv' j').symm) = j.insertNth x g := by
    funext s
    rcases Fin.eq_self_or_eq_succAbove j s with h | ⟨t, h⟩
    · rw [h]; simp
    · rw [h]; simp
  have h2 := congrFun (hz ((finSuccEquiv' j).trans (finSuccEquiv' j').symm)) (j'.insertNth x g)
  rw [perm_tensor_apply, h] at h2
  exact h2
end Formalism.CohomologicalDescent.Symmetrization
