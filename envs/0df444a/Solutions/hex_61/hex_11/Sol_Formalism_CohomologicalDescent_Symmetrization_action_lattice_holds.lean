-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.action_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T04:38:20.902577+00:00
-- url     : https://prove2.me/submissions/dc589288-488f-4793-859c-a7d59021ead7

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_19.hex_4e.Thm_Formalism_CohomologicalDescent_Symmetrization_word_specification_holds
import Theorems.hex_b6.hex_4d.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_equivariant_holds
import Theorems.hex_31.hex_8d.Thm_Formalism_CohomologicalDescent_Symmetrization_ActLattice_of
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
theorem solution : ActLattice := by
  first
  | exact (Formalism.CohomologicalDescent.Symmetrization.ActLattice_of Formalism.CohomologicalDescent.Symmetrization.symMap_equivariant_holds Formalism.CohomologicalDescent.Symmetrization.word_specification_holds)
  | (intros; exact (Formalism.CohomologicalDescent.Symmetrization.ActLattice_of Formalism.CohomologicalDescent.Symmetrization.symMap_equivariant_holds Formalism.CohomologicalDescent.Symmetrization.word_specification_holds))
  | (apply Formalism.CohomologicalDescent.Symmetrization.ActLattice_of <;> first | assumption | infer_instance)
