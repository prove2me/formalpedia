-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.zero_mem_sOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:53:17.43222+00:00
-- url     : https://prove2.me/submissions/1247ee87-676f-4157-b85a-6cbbca0f9d07

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_ca.hex_0a.Thm_Formalism_MainNotions_S_Gauge_zero_mem_eX
import Theorems.hex_e7.hex_f9.Thm_Formalism_MainNotions_S_Gauge_zero_mem_invD
import Theorems.hex_c9.hex_6f.Thm_Formalism_MainNotions_S_Gauge_fJ_zero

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
theorem _root_.solution (ε : Fin n → Bool) : (0 : MxC n) ∈ sOne ε :=
  ⟨⟨zero_mem_eX, zero_mem_invD⟩, by show fJ ε 0 ∈ (eX n).source; rw [fJ_zero]; exact zero_mem_eX⟩
end Formalism.MainNotions.S.Gauge
