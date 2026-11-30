-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:40:22.459075+00:00
-- url     : https://prove2.me/submissions/a42ea704-3ce3-45fd-b837-4881fb302533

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
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (EM : R → R → Module.End k M) (t : k) :
    (AA k EM (n + 1) t : Module.End k (Tens R P M (n + 1))) =
      (List.ofFn fun j : Fin n => t • (1 : Module.End k (Tens R P M (n + 1))) - xJM k EM j.castSucc).prod *
        (t • 1 - xJM k EM (Fin.last n)) := by
  unfold AA
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
end Formalism.CohomologicalDescent.Symmetrization
