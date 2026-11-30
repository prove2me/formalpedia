-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.continuous_hPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:29:30.76369+00:00
-- url     : https://prove2.me/submissions/60510770-44d4-40ec-ac37-a9321ba453fb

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
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : Continuous (hPart (k := k) (r := r)) := by
  unfold hPart
  refine continuous_pi fun i => continuous_pi fun j => ?_
  split_ifs
  · exact (continuous_apply j).comp (continuous_apply i)
  · exact continuous_const
  · exact continuous_const
end Formalism.MainNotions.BridgeCSB
