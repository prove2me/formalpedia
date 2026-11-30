-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.swap_adjacent_commute_jucysMurphy_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:55.382647+00:00
-- url     : https://prove2.me/submissions/c9cb9286-5677-4a0c-b78b-ac7ab409aead

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c9.hex_f6.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_mul_jucysMurphy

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
theorem _root_.solution (EM : R → R → Module.End k M) (j : Fin n) (hj : j.val + 1 < n) (l : Fin n)
    (h1 : l ≠ j) (h2 : l ≠ ⟨j.val + 1, hj⟩) :
    Commute (permY k (Equiv.swap j ⟨j.val + 1, hj⟩) : Module.End k (Tens R P M n)) (xJM k EM l) := by
  have h1' : l.val ≠ j.val := fun e => h1 (Fin.ext e)
  have h2' : l.val ≠ j.val + 1 := fun e => h2 (Fin.ext e)
  show _ * _ = _ * _
  rw [permSecond_mul_jucysMurphy, Equiv.swap_apply_of_ne_of_ne h1 h2, xJM]
  congr 2
  refine Finset.sum_equiv (Equiv.swap j ⟨j.val + 1, hj⟩) ?_ (fun _ _ => rfl)
  intro a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  by_cases ha : a = j
  · subst ha; rw [Equiv.swap_apply_left]; simp only; omega
  · by_cases hb : a = ⟨j.val + 1, hj⟩
    · subst hb; rw [Equiv.swap_apply_right]; simp only; omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
end Formalism.CohomologicalDescent.Symmetrization
