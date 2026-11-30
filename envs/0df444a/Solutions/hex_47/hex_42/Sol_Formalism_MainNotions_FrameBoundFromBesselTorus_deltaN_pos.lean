-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.deltaN_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:51:35.137361+00:00
-- url     : https://prove2.me/submissions/f2c4c279-39a3-4a37-932f-8260b81c1c56

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_5f.hex_a4.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_det_scE_ne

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
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) : 0 < deltaN k r κ τ := by
  rw [deltaN, dif_pos (scE_mem hκ hτ)]
  exact abs_pos.mpr (inv_ne_zero (det_scE_ne hκ hτ))
end Formalism.MainNotions.FrameBoundFromBesselTorus
