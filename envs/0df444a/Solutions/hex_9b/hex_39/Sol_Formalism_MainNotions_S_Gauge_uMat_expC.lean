-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.uMat_expC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:48:00.314067+00:00
-- url     : https://prove2.me/submissions/a001c710-14af-4946-af3f-c5bc4f8bff15

import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_S_Gauge_linT_apply
import Theorems.hex_97.hex_67.Thm_Formalism_MainNotions_S_Gauge_of_thetaExp
import Theorems.hex_66.hex_df.Thm_Formalism_MainNotions_S_Gauge_uMat_expG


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
theorem _root_.solution (ε : Fin n → Bool) (t : EL ε) : uMat (expC ε t) = Matrix.of (thetaExp ε t) := by
  rw [expC, uMat_expG, of_thetaExp, linT_apply]
end Formalism.MainNotions.S.Gauge
