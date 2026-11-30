-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.ofReal_ne_zero_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:12:35.373513+00:00
-- url     : https://prove2.me/submissions/cf693c19-c62f-4d6c-af4c-a5ba5ecb41d3

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords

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
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution {α : ℝ} (hα : 0 < α) : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
end Formalism.MainNotions.FrameBoundFromBesselTorus
