-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_eq_sum_position_products
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:14:08.327132+00:00
-- url     : https://prove2.me/submissions/34aa2206-7cc9-4dc5-aac5-285749de3e23

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_93.hex_db.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_commute_unitSecond
import Theorems.hex_bc.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_sum_unitSecond_products_eq_swap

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
theorem _root_.solution (EM : R → R → Module.End k M) (j : Fin n) :
    (xJM k EM j : Module.End k (Tens R P M n)) =
      ∑ a ∈ Finset.range (j.val + 1), ∑ b, ∑ b', factorGenerator k EM n a b b' * factorGenerator k EM n (j.val + 1) b' b := by
  have h0 : (Om k EM j : Module.End k (Tens R P M n)) =
      ∑ b, ∑ b', factorGenerator k EM n 0 b b' * factorGenerator k EM n (j.val + 1) b' b := by
    simp only [factorGenerator, dif_pos j.2, Fin.eta]
    rw [Om, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
      (onModule_commute_unitSecond k _ _ _ _).eq.symm
  have hG : ∀ j' : Fin n, j' < j →
      ∑ b, ∑ b', factorGenerator k EM n (j'.val + 1) b b' * factorGenerator k EM n (j.val + 1) b' b =
        (permY k (Equiv.swap j' j) : Module.End k (Tens R P M n)) := by
    intro j' hj'
    simp only [factorGenerator, dif_pos j'.2, dif_pos j.2, Fin.eta]
    exact sum_unitSecond_products_eq_swap k (ne_of_lt hj')
  have h1 : ∑ j' ∈ Finset.univ.filter (· < j), (permY k (Equiv.swap j' j) : Module.End k (Tens R P M n)) =
      ∑ a ∈ Finset.range j.val, ∑ b, ∑ b', factorGenerator k EM n (a + 1) b b' * factorGenerator k EM n (j.val + 1) b' b := by
    refine Finset.sum_nbij (fun j' => j'.val) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_range.2 (Fin.lt_def.1 (Finset.mem_filter.1 ha).2)
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro a ha
      have ha' : a < j.val := by simpa using ha
      exact ⟨⟨a, lt_trans ha' j.2⟩,
        Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 ha'⟩), rfl⟩
    · intro a ha
      exact (hG a (by simpa using ha)).symm
  rw [Finset.sum_range_succ', ← h0, ← h1, xJM]
  exact add_comm _ _
end Formalism.CohomologicalDescent.Symmetrization
