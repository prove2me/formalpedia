-- Prove2me | solution 2 for GlobalTheory.MeanDual.of_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:08:05.753814+00:00
-- url     : https://prove2.me/submissions/23bd6e79-689c-4beb-9bbc-5de98b65a34c

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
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
theorem solution (g h : MatInf E j) (w : InfinitePlace E) :
    Matrix.of ((g * h) w) = Matrix.of (g w) * Matrix.of (h w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
