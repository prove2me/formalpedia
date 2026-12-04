-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.transposition_commute_sum_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:11:35.631144+00:00
-- url     : https://prove2.me/submissions/a2002a1f-6a05-4b71-82c8-69f9d63f4ef9

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_6c.hex_9b.Thm_Formalism_CohomologicalDescent_Symmetrization_casimir_pair_commute_sum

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
theorem _root_.solution (i j : ℕ) (hij : i ≠ j) (c d : R) : Commute (positionTransposition ε i j) (ε i c d + ε j c d) :=
  casimir_pair_commute_sum (ε i) (ε j) (H1 i) (H1 j) (H2 i j hij) c d
end Formalism.CohomologicalDescent.Symmetrization
