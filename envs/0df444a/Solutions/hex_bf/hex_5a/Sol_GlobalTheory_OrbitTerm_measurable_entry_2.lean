-- Prove2me | solution 2 for GlobalTheory.OrbitTerm.measurable_entry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:40.38351+00:00
-- url     : https://prove2.me/submissions/85f65db1-8091-49bc-a86f-cf96dcf1ee02

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
theorem solution (w : InfinitePlace E) (a b : Fin j) : Measurable fun x : MatInf E j => x w a b := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
