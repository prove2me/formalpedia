-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.InWin.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:09:17.441112+00:00
-- url     : https://prove2.me/submissions/73479a94-6887-4e98-8df7-0286212ed35e

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems
namespace InWin
theorem _root_.solution {xa xb xa' xb' : ℝ} {X : Loc} (ha : xa ≤ xa') (hb : xb ≤ xb') (h : InWin xa xb X) :
    InWin xa' xb' X :=
  ⟨fun s hs => ⟨(h.1 s hs).1, by linarith [(h.1 s hs).2]⟩, fun s hs => ⟨(h.2 s hs).1, by linarith [(h.2 s hs).2]⟩⟩
end InWin
end Formalism.MainNotions.ColumnSystems
