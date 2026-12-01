-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.lowering_operators_commute
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T04:58:22.57046+00:00
-- url     : https://prove2.me/submissions/42b10227-2728-48fa-88c8-c8182f241761

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_8e.hex_23.Thm_Formalism_CohomologicalDescent_Symmetrization_jucys_murphy_commute_holds
import Theorems.hex_48.hex_4f.Thm_Formalism_CohomologicalDescent_Symmetrization_symmetric_commute_abstract_holds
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
theorem solution : AAComm := by
  first
  | exact (Formalism.CohomologicalDescent.Symmetrization.AAComm_of Formalism.CohomologicalDescent.Symmetrization.symmetric_commute_abstract_holds Formalism.CohomologicalDescent.Symmetrization.jucys_murphy_commute_holds)
  | (intros; exact (Formalism.CohomologicalDescent.Symmetrization.AAComm_of Formalism.CohomologicalDescent.Symmetrization.symmetric_commute_abstract_holds Formalism.CohomologicalDescent.Symmetrization.jucys_murphy_commute_holds))
  | (apply Formalism.CohomologicalDescent.Symmetrization.AAComm_of <;> first | assumption | infer_instance)
