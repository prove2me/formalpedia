-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.commute_jucysMurphy_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:27:24.487891+00:00
-- url     : https://prove2.me/submissions/648cfea7-f980-4300-be3a-23aae65617eb

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_b5.hex_1a.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_eq_sum_position_products
import Theorems.hex_19.hex_b1.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_positionGenerator_of_commute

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
theorem _root_.solution (EM : R → R → Module.End k M) (T : Module.End k (Tens R P M n))
    (h0 : ∀ a b, Commute T (onM k (EM a b))) (h1 : ∀ j a b, Commute T (unitY k j a b)) (j : Fin n) :
    Commute T (xJM k EM j) := by
  have hT := commute_positionGenerator_of_commute k EM T h0 h1
  rw [jucysMurphy_eq_sum_position_products]
  exact Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
    Commute.sum_right _ _ _ fun b' _ => (hT _ _ _).mul_right (hT _ _ _)
end Formalism.CohomologicalDescent.Symmetrization
