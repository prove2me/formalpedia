-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Mom.twD_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:45:56.025984+00:00
-- url     : https://prove2.me/submissions/e8632ca9-5e7d-4cce-b91d-b2dda8866613

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Mom
theorem _root_.solution (hr : 0 < r) (hi : r - 1 < 2 * r + k + 1) : twD k r ⟨r - 1, hi⟩ = -Complex.I := by
  unfold twD
  rw [if_pos (show r - 1 < r by omega)]
  have e : r - (r - 1) = 1 := by omega
  rw [e, pow_one]
end Formalism.MainNotions.S.Pv.Mom
