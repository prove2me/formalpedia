-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.lowering_operators_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:17:48.360263+00:00
-- url     : https://prove2.me/submissions/02396816-d331-4cfe-8719-ba23fd5cf31f

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_48.hex_4f.Thm_Formalism_CohomologicalDescent_Symmetrization_symmetric_commute_abstract_holds
import Theorems.hex_8e.hex_23.Thm_Formalism_CohomologicalDescent_Symmetrization_jucys_murphy_commute_holds
import Theorems.hex_1f.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_AAComm_of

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
theorem _root_.solution : AAComm := AAComm_of symmetric_commute_abstract_holds jucys_murphy_commute_holds
end Formalism.CohomologicalDescent.Symmetrization
