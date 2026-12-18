-- Prove2me | solution 1 for GlobalTheory.Fc.shape_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T01:05:23.169482+00:00
-- url     : https://prove2.me/submissions/03e8b03e-bd97-417f-b815-9618d32a83b1

import Mathlib
import Definitions.hex_2f.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_TopShape
import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ShapeOf
import Theorems.hex_39.hex_3a.Thm_GlobalTheory_Fc_of_hyps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc
namespace GlobalTheory.Fc
theorem _root_.solution : ∀ (V NR : Prop) (N : FamClass → Prop) (G : Prop), TopShape V NR N G → V → NR → Hyps N DRS → G :=
  fun V NR N G t hV hR h => GlobalTheory.Fc.of_hyps V NR N G t hV hR h
end GlobalTheory.Fc
