-- Prove2me | solution 1 for GlobalTheory.T.sizes_sizeG_sizeWords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:15:52.919124+00:00
-- url     : https://prove2.me/submissions/d7ed8858-d0ec-49f5-931c-3ab144cb81e6

import Mathlib
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeGSizeWords
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeGSizeWordsStatement
import Theorems.hex_72.hex_35.Thm_GlobalTheory_EX_szRow_sizeG_sizeWords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SzRow (fun _ _ L => SizeG L ∧ SizeWords L) := by
  first | exact @GlobalTheory.EX.szRow_sizeG_sizeWords | exact GlobalTheory.EX.szRow_sizeG_sizeWords | (intros; apply GlobalTheory.EX.szRow_sizeG_sizeWords <;> assumption)
end _root_.GlobalTheory.T
