-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.toSym_single_eq_single_content
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:25.110127+00:00
-- url     : https://prove2.me/submissions/24f56da3-094c-4910-95db-9691f74d9e9a

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_da.hex_82.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_apply_sum_fiber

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (g : Fin n → R × P) (u : M) :
    toSym k (Pi.single g u : Tens R P M n) = Pi.single (cont g) u := by
  funext m
  rw [toSym_apply_sum_fiber]
  by_cases h : cont g = m
  · subst h
    rw [Pi.single_eq_same, Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [hb]
    · intro hg; simp at hg
  · rw [Pi.single_apply, if_neg (fun h' => h h'.symm)]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [Pi.single_apply, if_neg]
    rintro rfl; exact h hb
end Formalism.CohomologicalDescent.Symmetrization
