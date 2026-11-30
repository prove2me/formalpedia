-- Prove2me | solution 1 for GlobalTheory.T.dataConditions_of_global_and_real_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:39:32.638629+00:00
-- url     : https://prove2.me/submissions/ba9683fe-ee7f-4342-a6cb-e7460c0d1a9e

import Mathlib
import Definitions.hex_5d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DataConditionsOfGlobalAndRealRows
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DataConditionsOfGlobalAndRealRowsStatement
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Diag_PG_data_of_rows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S GlobalTheory.Diag.PG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (D : D7) (Cg C0 : ℝ), Glob0 D x eps CD Cg → Nodes D x eps → ArithmeticConditionsOfDatum D → DuWin D C0 → StandingNumericalData D C0 := by
  first | exact @GlobalTheory.Diag.PG.data_of_rows | exact GlobalTheory.Diag.PG.data_of_rows | (intros; apply GlobalTheory.Diag.PG.data_of_rows <;> assumption)
end _root_.GlobalTheory.T
