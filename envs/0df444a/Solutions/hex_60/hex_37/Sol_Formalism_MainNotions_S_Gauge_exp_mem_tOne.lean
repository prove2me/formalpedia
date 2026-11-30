-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.exp_mem_tOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:41.243228+00:00
-- url     : https://prove2.me/submissions/ce4c4d30-82cd-4b9a-9c9f-68fd8db740f0

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_e4.hex_89.Thm_Formalism_MainNotions_S_Gauge_logM_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution {ε : Fin n → Bool} {X : MxC n} (hX : X ∈ sOne ε) : NormedSpace.exp X ∈ tOne ε := by
  refine ⟨(eX n).map_source hX.1.1, ?_⟩
  show logM n (NormedSpace.exp X) ∈ sOne ε
  rw [logM_exp hX.1.1]; exact hX
end Formalism.MainNotions.S.Gauge
