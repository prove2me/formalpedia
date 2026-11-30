-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.measurable_cjM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:48:00.550059+00:00
-- url     : https://prove2.me/submissions/055a54a6-a10a-4e1f-bf28-b243e2e5173e

import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_2b.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTwMeas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution : Measurable (cjM (k := k) (r := r)) := by
  have : Continuous (cjM (k := k) (r := r)) := by
    have h : Continuous (fun x : Mt k r => (twT k r * Matrix.of x * twTi k r : Matrix _ _ ℂ)) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact h
  exact this.measurable
end Formalism.MainNotions.S.Pv.Mom
