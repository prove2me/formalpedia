-- Prove2me | solution 2 for Formalism.L2.G.Pend.vB_vJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:49:43.106315+00:00
-- url     : https://prove2.me/submissions/e70d47c0-72e8-473d-8ebe-8c8e4dc6dd1e

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (v : X.Pl) : X.vB j (X.vJ j v) = v := by
  exact Fin.ext rfl
end Formalism.L2.G.Pend
