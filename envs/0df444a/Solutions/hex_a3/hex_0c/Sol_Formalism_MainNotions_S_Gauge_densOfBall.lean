-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.densOfBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:42:42.931389+00:00
-- url     : https://prove2.me/submissions/7620d76e-42af-4e13-89ce-68db5b5aae93

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_e0.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensD
import Theorems.hex_d3.hex_81.Thm_Formalism_MainNotions_S_Gauge_tendsto_ratioAt_of_ball
import Theorems.hex_f3.hex_33.Thm_Formalism_MainNotions_S_Gauge_gaugeU_eq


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
theorem _root_.solution (ε : Fin n → Bool) : DensOfBall ε := by
  rintro ⟨c, hc, s, hs, hb⟩
  have ht := tendsto_ratioAt_of_ball hc hs hb
  have he := gaugeU_eq ht
  exact ⟨he ▸ ht, he ▸ hc⟩
end Formalism.MainNotions.S.Gauge
