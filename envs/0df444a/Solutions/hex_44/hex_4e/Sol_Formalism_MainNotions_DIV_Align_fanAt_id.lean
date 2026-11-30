-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Align.fanAt_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:22.952639+00:00
-- url     : https://prove2.me/submissions/28b55e59-f82c-4c0c-a92b-74c94b5cc91e

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Align
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Align
theorem _root_.solution (D : D7) (V : DivX D) (P : PrinLev V) : FanAt D V P :=
  fun _ _ _ _ _ => ⟨1, 1, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
end Formalism.MainNotions.DIV.Align
