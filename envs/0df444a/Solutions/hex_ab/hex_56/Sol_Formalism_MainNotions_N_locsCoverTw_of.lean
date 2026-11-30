-- Prove2me | solution 1 for Formalism.MainNotions.N.locsCoverTw_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:37:21.517799+00:00
-- url     : https://prove2.me/submissions/f4451e51-34e6-4cf3-b8e4-5272e84016ed

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
namespace Formalism.MainNotions.N
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : D.nd.LocsCover) : LocsCoverTw D := by
  exact h
end Formalism.MainNotions.N
