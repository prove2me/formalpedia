-- Prove2me | solution 1 for GlobalTheory.Fc.Sg.baseSigns_of_bPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T21:02:01.920814+00:00
-- url     : https://prove2.me/submissions/c839780d-e5b3-45b8-a1c2-5a61b49d22af

import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BaseSignsOfVal
import Theorems.hex_3a.hex_d4.Thm_GlobalTheory_Fc_Sg_baseSigns_of_val
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Sg
open GlobalTheory.LvT.WtSign Formalism.MainNotions.product_first_zeroth_parts
namespace GlobalTheory.Fc.Sg
theorem _root_.solution : ∀ (K : Ctx) (β : BPt K), GlobalTheory.LvT.WtSign.BaseSigns β.X.B :=
  fun _ β => baseSigns_of_val β.X β.p.L β.val
end GlobalTheory.Fc.Sg
