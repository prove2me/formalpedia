-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.transposition_commute_sum_shared
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:41.668677+00:00
-- url     : https://prove2.me/submissions/814a7168-88c6-4f94-b30f-0a152fdee8c5

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_7f.hex_65.Thm_Formalism_CohomologicalDescent_Symmetrization_transposition_commute_disjoint
import Theorems.hex_86.hex_b2.Thm_Formalism_CohomologicalDescent_Symmetrization_transposition_commute_sum_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {A R : Type*} [Ring A] [Fintype R] [DecidableEq R]
variable (ε : ℕ → R → R → A) (H1 : ∀ j, GlRel (ε j))
  (H2 : ∀ i j, i ≠ j → ∀ a b c d, Commute (ε i a b) (ε j c d))
include H1 H2
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (i j l : ℕ) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    Commute (positionTransposition ε i j) (positionTransposition ε i l + positionTransposition ε j l) := by
  have h : positionTransposition ε i l + positionTransposition ε j l = ∑ c, ∑ d, (ε i c d + ε j c d) * ε l d c := by
    simp only [positionTransposition, add_mul, Finset.sum_add_distrib]
  rw [h]
  refine Commute.sum_right _ _ _ fun b _ => Commute.sum_right _ _ _ fun b' _ => ?_
  exact Commute.mul_right (transposition_commute_sum_pair ε H1 H2 i j hij _ _) (transposition_commute_disjoint ε H2 i j l hli hlj _ _)
end Formalism.CohomologicalDescent.Symmetrization
