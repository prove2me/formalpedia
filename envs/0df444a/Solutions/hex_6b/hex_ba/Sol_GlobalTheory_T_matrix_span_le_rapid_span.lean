-- Prove2me | solution 1 for GlobalTheory.T.matrix_span_le_rapid_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:59.289242+00:00
-- url     : https://prove2.me/submissions/971c9f73-9e4e-4586-9df5-bc92b8810ed9

import Mathlib
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSpanLeRapidSpan
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_99.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSpanLeRapidSpanStatement
import Theorems.hex_e2.hex_8f.Thm_GlobalTheory_JSW_mspan_le_rspan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (π : GlobalTheory.CuspRep.CuspSub E a), GlobalTheory.JSW.mspan π ≤ GlobalTheory.JSW.rspan π := by
  first | exact @GlobalTheory.JSW.mspan_le_rspan | exact GlobalTheory.JSW.mspan_le_rspan | (intros; apply GlobalTheory.JSW.mspan_le_rspan <;> assumption)
end _root_.GlobalTheory.T
