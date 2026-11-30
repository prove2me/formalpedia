-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.one_le_orbitWindowCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:03:25.525728+00:00
-- url     : https://prove2.me/submissions/a74ecf4e-1dcf-4f7c-811a-ddccf447dcdb

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (r : ℕ) (de h x : ℝ) : 1 ≤ orbitWindowCount r de h x := by
  unfold orbitWindowCount
  omega
end Formalism.MainNotions.Pf14
