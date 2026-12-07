-- Prove2me | solution 2 for Formalism.MainNotions.FrameBoundFromBesselTorus.J_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:12:28.03064+00:00
-- url     : https://prove2.me/submissions/6607fe38-9cf3-4887-9c3b-687ac1b60ed1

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
theorem solution (L : LocBessel k r) (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (g : Mx k r) :
    L.J F g = ∫ p, besselIntg L F g p ∂(pairMeas L) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
