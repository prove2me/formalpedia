-- Prove2me | solution 1 for Formalism.L2.G.Pend.CEmb.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:10:31.048332+00:00
-- url     : https://prove2.me/submissions/1250a0e4-012f-4c61-91bc-03ac6b32510b

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible
import Theorems.hex_2d.hex_d2.Thm_Formalism_L2_G_Pend_mem_OcC
import Theorems.hex_24.hex_38.Thm_Formalism_L2_G_Pend_norm_le_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
namespace Formalism.L2.G.Pend
namespace CEmb
theorem _root_.solution {X : Sys p} (E : CEmb X.G) [IsFractionRing X.G.O X.G.Kf] (x : X.G.Kf) :
    E.iK x ∈ OcC p ↔ x ∈ X.intK := by
  rw [mem_OcC, norm_le_one_iff E.iK E.int]
  rfl
end CEmb
end Formalism.L2.G.Pend
