-- Prove2me | solution 1 for GlobalTheory.Fc.Cv.OverCols.and_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:48:32.412575+00:00
-- url     : https://prove2.me/submissions/7189b096-887f-40e4-9594-61cfb322eb7c

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Cv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}
namespace GlobalTheory.Fc.Cv
namespace OverCols
theorem _root_.solution {Q R : V4.Slot} (h : OverCols Q) : OverCols fun K X f T c => Q K X f T c ∧ R K X f T c :=
  fun K X f T c t => h K X f T c t.1
end OverCols
end GlobalTheory.Fc.Cv
