-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.tV_wb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:53:59.469891+00:00
-- url     : https://prove2.me/submissions/7f48d81d-48a6-4632-8757-ef8589f7809e

import Definitions.hex_9e.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousCjIT
import Definitions.hex_15.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DMiMulVecApply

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
theorem _root_.solution (i : Fin (2 * r + k + 1)) (h1 : r ≤ i.val) (h2 : i.val ≤ r + k) : tV k r κ τ i = 1 := by
  unfold tV; rw [if_neg (by omega), if_pos h2]
end Formalism.MainNotions.FrameBoundFromBesselTorus
