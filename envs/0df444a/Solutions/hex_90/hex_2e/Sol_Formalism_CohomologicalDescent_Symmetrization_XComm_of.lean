-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.XComm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:27:18.871756+00:00
-- url     : https://prove2.me/submissions/75b0f4a6-0453-4b4a-bd6b-18c25b511c5a

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_ba.hex_30.Thm_Formalism_CohomologicalDescent_Symmetrization_glRel_factorGenerator
import Theorems.hex_05.hex_2d.Thm_Formalism_CohomologicalDescent_Symmetrization_factorGenerator_commute_of_ne
import Theorems.hex_b5.hex_1a.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_eq_sum_position_products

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (h : JMCommAbstract) : XComm := by
  intro k R P M _ _ _ _ _ _ EM hEM n i j
  rw [jucysMurphy_eq_sum_position_products, jucysMurphy_eq_sum_position_products]
  exact (h (Module.End k (Tens R P M n)) R (factorGenerator k EM n) (glRel_factorGenerator k hEM)
    (factorGenerator_commute_of_ne k EM)).1 (i.val + 1) (j.val + 1)
end Formalism.CohomologicalDescent.Symmetrization
