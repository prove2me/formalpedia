-- Prove2me | solution 1 for GlobalTheory.T.sizes_sizeLa_sizeRho_sizeBot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:46:24.641516+00:00
-- url     : https://prove2.me/submissions/1822d31a-acb8-4519-bb4a-722e0893be73

import Mathlib
import Definitions.hex_06.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLaRhoBot
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_e4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLaRhoBotStatement
import Theorems.hex_1f.hex_72.Thm_GlobalTheory_EX_szRow_la_rho_bot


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
theorem _root_.solution : SzRow (fun _ _ L => SizeLa L ∧ SizeRho L ∧ SizeBot L) := by
  first | exact @GlobalTheory.EX.szRow_la_rho_bot | exact GlobalTheory.EX.szRow_la_rho_bot | (intros; apply GlobalTheory.EX.szRow_la_rho_bot <;> assumption)
end _root_.GlobalTheory.T
