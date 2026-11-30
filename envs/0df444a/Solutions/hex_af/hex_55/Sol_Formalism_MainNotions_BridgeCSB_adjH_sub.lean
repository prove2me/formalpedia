-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.adjH_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:15:01.435112+00:00
-- url     : https://prove2.me/submissions/e6d1c34e-916a-4bde-a9b5-7be0ac337291

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution (X Y : Mat k r) : adjH (X - Y) = adjH X - adjH Y := by
  unfold adjH; rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
end Formalism.MainNotions.BridgeCSB
