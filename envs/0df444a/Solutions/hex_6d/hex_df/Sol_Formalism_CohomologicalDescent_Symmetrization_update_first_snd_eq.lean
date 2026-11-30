-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.update_first_snd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:38:38.53344+00:00
-- url     : https://prove2.me/submissions/ead17a82-dfe9-4f56-b838-eeb34977b771

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution [DecidableEq (Fin n)] (g : Fin n → R × P) (i : Fin n) (b : R) (s : Fin n) :
    (Function.update g i (b, (g i).2) s).2 = (g s).2 := by
  by_cases h : s = i
  · subst h; simp
  · rw [Function.update_of_ne h]
end Formalism.CohomologicalDescent.Symmetrization
