-- Prove2me | solution 1 for Formalism.MainNotions.J.levelColumn_of_sharpBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:13.473552+00:00
-- url     : https://prove2.me/submissions/9b2e2e5c-9054-4d53-a8c1-5f6dc8a2f281

import Definitions.hex_62.hex_b2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLj
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Theorems.hex_06.hex_00.Thm_Formalism_MainNotions_J_ColGe0_atT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {Dx : DivX D} {T : TwForms D} (h5 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp D u) (hTw : LevelPrimeColumnOtherTuples D Dx T) :
    ValuationAtLevelPrime D Dx T := fun u w hw μ hQ x hx =>
  ⟨fun _ => ColGe0_atT D u (h5 u) w hw x hx, fun hμ => hTw u w hw μ hμ hQ x hx⟩
end Formalism.MainNotions.J
