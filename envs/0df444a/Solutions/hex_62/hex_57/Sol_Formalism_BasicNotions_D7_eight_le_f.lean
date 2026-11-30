-- Prove2me | solution 1 for Formalism.BasicNotions.D7.eight_le_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:44:23.954346+00:00
-- url     : https://prove2.me/submissions/ee90f014-cbde-4a96-b5fc-74db607abd80

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Theorems.hex_e2.hex_fa.Thm_Formalism_HC_Frame_two_pow_le_ord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace D7
theorem _root_.solution (D : D7) : 8 ≤ D.R.f := by
  have h : 2 ≤ D.R.e := D.host.two_le_e
  have h4 : 2 ^ 2 ≤ 2 ^ D.R.e := Nat.pow_le_pow_right (by norm_num) h
  have h5 : 2 ^ D.R.e ≤ D.R.ord := D.R.toFrame.two_pow_le_ord
  unfold Ranks.f Ranks.n
  omega
end D7
end Formalism.BasicNotions
