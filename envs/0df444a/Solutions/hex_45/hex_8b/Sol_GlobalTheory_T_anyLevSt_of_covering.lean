-- Prove2me | solution 1 for GlobalTheory.T.anyLevSt_of_covering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:17:31.549082+00:00
-- url     : https://prove2.me/submissions/0588e5d7-f7ce-4f25-bf2e-b416678e6ce9

import Mathlib
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringHypAnyLevel
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringPrintsAnyLevelStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_33.hex_1f.Thm_GlobalTheory_DetHT_AnyLev_anyLev
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DetHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → AnyLevSt := by
  first | exact @GlobalTheory.DetHT.AnyLev.anyLev | exact GlobalTheory.DetHT.AnyLev.anyLev | (intros; apply GlobalTheory.DetHT.AnyLev.anyLev <;> assumption)
end _root_.GlobalTheory.T
