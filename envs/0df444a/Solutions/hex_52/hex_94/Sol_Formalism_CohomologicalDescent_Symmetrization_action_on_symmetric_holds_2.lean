-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.action_on_symmetric_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:59:50.921588+00:00
-- url     : https://prove2.me/submissions/c9a3e3dc-83bb-4c06-9879-5c3eb16ae641

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_19.hex_4e.Thm_Formalism_CohomologicalDescent_Symmetrization_word_specification_holds
import Theorems.hex_b6.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_equivariant_holds
import Theorems.hex_cf.hex_56.Thm_Formalism_CohomologicalDescent_Symmetrization_ActSpec_of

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
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : ActSpec := ActSpec_of symMap_equivariant_holds word_specification_holds
end Formalism.CohomologicalDescent.Symmetrization
