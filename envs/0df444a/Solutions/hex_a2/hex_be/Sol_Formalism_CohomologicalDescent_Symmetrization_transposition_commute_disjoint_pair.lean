-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.transposition_commute_disjoint_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:04:09.815136+00:00
-- url     : https://prove2.me/submissions/33be1a8c-3291-4275-9c20-1f9f0c79ce8b

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_7f.hex_65.Thm_Formalism_CohomologicalDescent_Symmetrization_transposition_commute_disjoint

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
include H2
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (i j l m : ℕ) (hli : l ≠ i) (hlj : l ≠ j) (hmi : m ≠ i) (hmj : m ≠ j) :
    Commute (positionTransposition ε i j) (positionTransposition ε l m) := by
  rw [positionTransposition.eq_1 ε l m]
  refine Commute.sum_right _ _ _ fun b _ => Commute.sum_right _ _ _ fun b' _ => ?_
  exact Commute.mul_right (transposition_commute_disjoint ε H2 i j l hli hlj _ _) (transposition_commute_disjoint ε H2 i j m hmi hmj _ _)
end Formalism.CohomologicalDescent.Symmetrization
