-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.iota_symMap_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:12:11.999696+00:00
-- url     : https://prove2.me/submissions/03ccaacf-4fdb-4505-9196-1145ca1567d4

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_19.hex_4e.Thm_Formalism_CohomologicalDescent_Symmetrization_word_specification_holds
import Theorems.hex_b6.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_equivariant_holds
import Theorems.hex_3c.hex_e5.Thm_Formalism_CohomologicalDescent_Symmetrization_IotaMu_of
import Theorems.hex_87.hex_4f.Thm_Formalism_CohomologicalDescent_Symmetrization_lowering_operators_commute
import Theorems.hex_d0.hex_b6.Thm_Formalism_CohomologicalDescent_Symmetrization_iteration_holds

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
theorem _root_.solution : IotaMu := IotaMu_of lowering_operators_commute symMap_equivariant_holds word_specification_holds iteration_holds
end Formalism.CohomologicalDescent.Symmetrization
