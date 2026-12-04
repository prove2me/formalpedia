-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:55.791852+00:00
-- url     : https://prove2.me/submissions/85d33e64-d4b0-4245-9983-a3db70cef8ec

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_e2.hex_7a.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_apply_formula
import Theorems.hex_b2.hex_27.Thm_Formalism_CohomologicalDescent_Symmetrization_mixedCasimir_apply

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (EM : R → R → Module.End k M) (j : Fin n) (z : Tens R P M n) (g) :
    xJM k EM j z g = ∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2))) +
      ∑ j' ∈ Finset.univ.filter (· < j), z (fun s => ((g (Equiv.swap j' j s)).1, (g s).2)) := by
  unfold xJM
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Pi.add_apply, Finset.sum_apply, mixedCasimir_apply,
    permSecond_apply_formula]
end Formalism.CohomologicalDescent.Symmetrization
