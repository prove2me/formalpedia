-- Prove2me | solution 1 for GlobalTheory.T.schwartz_rapid_decay_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:09.284479+00:00
-- url     : https://prove2.me/submissions/afbd8cac-8c20-4111-b054-97d079e4f002

import Mathlib
import Definitions.hex_d5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumn
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_6b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumnStatement
import Theorems.hex_c9.hex_47.Thm_GlobalTheory_JSW_isRapidInf_colU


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
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (r : ℕ) (f : SchwartzMap (Fin a → GlobalTheory.CuspRep.Cinf E) ℂ), GlobalTheory.JSW.IsRapidInf (volume : Measure (Fin a → GlobalTheory.CuspRep.Cinf E)) (fun x => f x) (GlobalTheory.JSW.colU r) := by
  first | exact @GlobalTheory.JSW.isRapidInf_colU | exact GlobalTheory.JSW.isRapidInf_colU | (intros; apply GlobalTheory.JSW.isRapidInf_colU <;> assumption)
end _root_.GlobalTheory.T
