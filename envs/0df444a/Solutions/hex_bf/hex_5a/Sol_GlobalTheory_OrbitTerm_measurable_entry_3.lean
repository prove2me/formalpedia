-- Prove2me | solution 3 for GlobalTheory.OrbitTerm.measurable_entry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:38.494703+00:00
-- url     : https://prove2.me/submissions/3f4537f3-c6cc-43ea-b804-574342f80999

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold MatInf; first | fun_prop | continuity | measurability | simp_all | aesop)
