-- Prove2me | solution 1 for GlobalTheory.T.explicitChoice_sizeNodes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:32.747141+00:00
-- url     : https://prove2.me/submissions/08e9a4e2-ecd2-4c88-8ce3-094cd719f9a1

import Mathlib
import Definitions.hex_57.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeNodes
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeNodesStatement
import Theorems.hex_94.hex_62.Thm_GlobalTheory_EX_szRow_sizeNodes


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
theorem _root_.solution : SzRow (fun _ _ L => SizeNodes L) := by
  first | exact @GlobalTheory.EX.szRow_sizeNodes | exact GlobalTheory.EX.szRow_sizeNodes | (intros; apply GlobalTheory.EX.szRow_sizeNodes <;> assumption)
end _root_.GlobalTheory.T
