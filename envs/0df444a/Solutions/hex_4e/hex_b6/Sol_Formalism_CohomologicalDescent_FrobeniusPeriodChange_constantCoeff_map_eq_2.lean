-- Prove2me | solution 2 for Formalism.CohomologicalDescent.FrobeniusPeriodChange.constantCoeff_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:32.359387+00:00
-- url     : https://prove2.me/submissions/edf60524-9cb9-4b01-8b0d-b49e0a60f97f

import Mathlib
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_b0.hex_2f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeightDescentMinors
import Definitions.hex_66.hex_97.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RegularCuspidalTrace
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.FrobeniusPeriodChange
open Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors
variable {ι : Type} {t n : ℕ} {O F : Type} [CommRing O] [Field F]
theorem solution (red : O →+* F) (y : O⟦X⟧) :
    constantCoeff (PowerSeries.map red y) = red (constantCoeff y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
