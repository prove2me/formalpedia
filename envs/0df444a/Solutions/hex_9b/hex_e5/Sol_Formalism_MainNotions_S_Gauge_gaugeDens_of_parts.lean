-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.gaugeDens_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:42:30.735418+00:00
-- url     : https://prove2.me/submissions/d61d2c84-72a2-4c38-89c5-45b0eb92530f

import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (h1 : ChartNhd ε) (h2 : TransC ε) (h3 : JacInv ε) (h4 : LocInvOf ε)
    (h5 : BallFormOf ε) (h6 : DensOfBall ε) : GaugeDens ε :=
  h6 (h5 h1 (h4 h2 h3))
end Formalism.MainNotions.S.Gauge
