-- Prove2me | solution 1 for GlobalTheory.Core.AtG.colA_of_colStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:05.768244+00:00
-- url     : https://prove2.me/submissions/81ded8e4-9fac-4e5f-a306-3ddc60eeaaaa

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PsiGeOn
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SumConsecutiveRanks
import Theorems.hex_4f.hex_d9.Thm_GlobalTheory_Core_AtG_errStep_le_errF
import Theorems.hex_78.hex_d8.Thm_GlobalTheory_Core_AtG_colGe_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable (D : D7) (EX : ErrX D) (u : D.what₂.Word)
namespace GlobalTheory.Core.AtG
theorem _root_.solution (h : ColStep D EX u) : ColA D EX u := fun i w hw x hx =>
  colGe_of_le D u w x (by linarith [errStep_le_errF D]) (h i w hw x hx)
end GlobalTheory.Core.AtG
