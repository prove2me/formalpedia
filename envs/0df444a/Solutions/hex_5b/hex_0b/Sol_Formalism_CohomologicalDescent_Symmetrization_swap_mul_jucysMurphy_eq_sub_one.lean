-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.swap_mul_jucysMurphy_eq_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:57.348254+00:00
-- url     : https://prove2.me/submissions/ed0295f1-ec7d-4b21-af1e-9a3eda0e3db8

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_b8.hex_3c.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_mul
import Theorems.hex_78.hex_b7.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_one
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
theorem _root_.solution (EM : R → R → Module.End k M) (j : Fin n) (hj : j.val + 1 < n) :
    (permY k (Equiv.swap j ⟨j.val + 1, hj⟩) * xJM k EM j : Module.End k (Tens R P M n)) =
        xJM k EM ⟨j.val + 1, hj⟩ * permY k (Equiv.swap j ⟨j.val + 1, hj⟩) - 1 := by
  have hss : (permY k (Equiv.swap j ⟨j.val + 1, hj⟩) * permY k (Equiv.swap j ⟨j.val + 1, hj⟩) :
      Module.End k (Tens R P M n)) = 1 := by
    rw [← permOnTensor_mul, Equiv.swap_mul_self, permSecond_one]
  have hfil : (Finset.univ.filter (· < (⟨j.val + 1, hj⟩ : Fin n))) = insert j (Finset.univ.filter (· < j)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hsum : ∑ j' ∈ Finset.univ.filter (· < j),
      (permY k (Equiv.swap (Equiv.swap j ⟨j.val + 1, hj⟩ j') (Equiv.swap j ⟨j.val + 1, hj⟩ j)) :
        Module.End k (Tens R P M n)) =
      ∑ j' ∈ Finset.univ.filter (· < j), permY k (Equiv.swap j' ⟨j.val + 1, hj⟩) := by
    refine Finset.sum_congr rfl fun j' hj' => ?_
    have h1 : j'.val < j.val := Fin.lt_def.1 (Finset.mem_filter.1 hj').2
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
    · intro e; rw [e] at h1; exact lt_irrefl _ h1
    · intro e; rw [e] at h1; simp at h1
  rw [permSecond_mul_jucysMurphy, hsum, Equiv.swap_apply_left, xJM, hfil, Finset.sum_insert (by simp)]
  rw [add_mul, add_mul, add_mul, hss]
  abel
end Formalism.CohomologicalDescent.Symmetrization
