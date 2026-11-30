-- Prove2me | solution 1 for GlobalTheory.Core.AtG.colCoarse_of_colA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:07.348643+00:00
-- url     : https://prove2.me/submissions/a66c8518-0eb5-4b7e-8c87-cc7b7a88193f

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PsiGeOn
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SumConsecutiveRanks
import Theorems.hex_78.hex_bb.Thm_GlobalTheory_Core_AtG_errF_le_errA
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
theorem _root_.solution (h : ColA D EX u) : ColCoarse D EX u := fun i w hw x hx =>
  colGe_of_le D u w x (by linarith [(errF_le_errA D).2]) (h i w hw x hx)
end GlobalTheory.Core.AtG
