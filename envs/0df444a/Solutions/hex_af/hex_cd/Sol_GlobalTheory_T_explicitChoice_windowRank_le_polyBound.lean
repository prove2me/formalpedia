-- Prove2me | solution 1 for GlobalTheory.T.explicitChoice_windowRank_le_polyBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:34.802145+00:00
-- url     : https://prove2.me/submissions/cf362394-ff9f-4684-8bf6-622f122d3ef3

import Mathlib
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceWindowRankLePolyBound
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceWindowRankLePolyBoundStatement
import Theorems.hex_9e.hex_9d.Thm_GlobalTheory_EX_szRow_nW_le_PP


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
theorem _root_.solution : SzRow (fun C D L => ((2 * (D.R.f : ℝ) * D.R.m) ^ 4 * ((nWv D.R L.sc : ℕ) : ℝ) ≤ (C.T.CP * zBase L ^ C.T.eP)) ∧ (((nWv D.R L.sc : ℕ) : ℝ) ≤ (C.T.CP * zBase L ^ C.T.eP))) := by
  first | exact @GlobalTheory.EX.szRow_nW_le_PP | exact GlobalTheory.EX.szRow_nW_le_PP | (intros; apply GlobalTheory.EX.szRow_nW_le_PP <;> assumption)
end _root_.GlobalTheory.T
