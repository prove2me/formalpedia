-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.map_cjT_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:03.788001+00:00
-- url     : https://prove2.me/submissions/1735e46f-a88c-48d7-a119-6580d6676493

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (μ : Measure (Mt k r)) : (μ.map (cjT k r κ τ)) Set.univ = μ Set.univ := by
  rw [Measure.map_apply measurable_cjT MeasurableSet.univ, Set.preimage_univ]
end Formalism.MainNotions.FrameBoundFromBesselTorus
