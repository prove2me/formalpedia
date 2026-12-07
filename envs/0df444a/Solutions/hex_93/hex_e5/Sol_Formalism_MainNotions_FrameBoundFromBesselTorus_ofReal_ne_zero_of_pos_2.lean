-- Prove2me | solution 2 for Formalism.MainNotions.FrameBoundFromBesselTorus.ofReal_ne_zero_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:59:38.839659+00:00
-- url     : https://prove2.me/submissions/1f8d49b4-41d6-499e-bb79-faf71176e0a1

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
theorem solution {α : ℝ} (hα : 0 < α) : ENNReal.ofReal α ≠ 0 := by 
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos
