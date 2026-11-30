-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.weightOfMultiset_eq_sum_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:48:41.377843+00:00
-- url     : https://prove2.me/submissions/0527b4f9-0838-4194-80f1-29faf76ad16c

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_02.hex_1a.Thm_Formalism_CohomologicalDescent_Symmetrization_weightOfMultiset_cons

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
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (s : Multiset (R × P)) : weightOfMultiset s = (s.map letterRoot).sum := by
  induction s using Multiset.induction_on with
  | empty => funext a; rcases a with a | a <;> simp [weightOfMultiset]
  | cons v s ih => rw [weightOfMultiset_cons, Multiset.map_cons, Multiset.sum_cons, ih]
end Formalism.CohomologicalDescent.Symmetrization
