-- Prove2me | solution 1 for GlobalTheory.EX.szRow_sizeLstar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:33:58.839838+00:00
-- url     : https://prove2.me/submissions/214fa210-e51e-48af-a62d-7b45d32bb8ae

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_5d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLStar
import Definitions.hex_31.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeLstar
import Theorems.hex_68.hex_23.Thm_GlobalTheory_EX_szRow_lStar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution : SzRow (fun _ _ L => SizeLstar L) := szRow_lStar
end GlobalTheory.EX
