-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.jucys_murphy_commute_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:46.12364+00:00
-- url     : https://prove2.me/submissions/a89e5ad5-1380-464e-b411-b2b94079e39f

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_7f.hex_65.Thm_Formalism_CohomologicalDescent_Symmetrization_transposition_commute_disjoint
import Theorems.hex_86.hex_b2.Thm_Formalism_CohomologicalDescent_Symmetrization_transposition_commute_sum_pair
import Theorems.hex_b1.hex_a9.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_sum_of_commute_pair_and_rest
import Theorems.hex_d0.hex_4b.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_partial_jucysMurphy_sums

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : JMCommAbstract := by
  intro A R _ _ _ ε H1 H2
  refine ⟨?_, ?_⟩
  · intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact commute_partial_jucysMurphy_sums ε H1 H2 i j h
    · subst h; exact Commute.refl _
    · exact (commute_partial_jucysMurphy_sums ε H1 H2 j i h).symm
  · intro j m c d hjm
    refine Commute.sum_left _ _ _ fun a ha => ?_
    have haj : a < j := Finset.mem_range.1 ha
    refine commute_sum_of_commute_pair_and_rest _ (fun i => ε i c d) _ a j (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 hjm)
      (by omega) (transposition_commute_sum_pair ε H1 H2 a j (by omega) c d) ?_
    intro b _ hba hbj
    exact transposition_commute_disjoint ε H2 a j b hba hbj c d
end Formalism.CohomologicalDescent.Symmetrization
