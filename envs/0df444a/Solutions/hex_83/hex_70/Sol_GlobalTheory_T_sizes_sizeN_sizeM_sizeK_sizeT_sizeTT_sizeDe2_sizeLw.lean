-- Prove2me | solution 1 for GlobalTheory.T.sizes_sizeN_sizeM_sizeK_sizeT_sizeTT_sizeDe2_sizeLw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:08:08.93893+00:00
-- url     : https://prove2.me/submissions/acc541c8-86ec-470d-bbb6-8ff47ae325a9

import Mathlib
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankSizes
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_c1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankSizesStatement
import Theorems.hex_f7.hex_1f.Thm_GlobalTheory_EX_szRow_rankSizes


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
theorem _root_.solution : SzRow (fun _ _ L => SizeN L ∧ SizeM L ∧ SizeK L ∧ SizeT L ∧ SizeTT L ∧ SizeDe2 L ∧ SizeLw L) := by
  first | exact @GlobalTheory.EX.szRow_rankSizes | exact GlobalTheory.EX.szRow_rankSizes | (intros; apply GlobalTheory.EX.szRow_rankSizes <;> assumption)
end _root_.GlobalTheory.T
