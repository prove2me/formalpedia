-- Prove2me | solution 1 for GlobalTheory.MeanDual.measurableSet_detNorm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:51:02.495561+00:00
-- url     : https://prove2.me/submissions/abee353d-4854-446f-a18b-f1f8fb0d5200

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Theorems.hex_7b.hex_bb.Thm_GlobalTheory_MeanDual_continuous_detNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.MeanDual
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.MeanDual
theorem _root_.solution : MeasurableSet {g : MatInf E j | 0 < detNorm E j g} :=
  (isOpen_lt continuous_const (continuous_detNorm E j)).measurableSet
end GlobalTheory.MeanDual
