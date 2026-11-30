-- Prove2me | solution 1 for GlobalTheory.MeanDual.invT_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:01:05.90014+00:00
-- url     : https://prove2.me/submissions/de1fdc49-19aa-4795-bdf0-950856298f93

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Theorems.hex_34.hex_29.Thm_GlobalTheory_MeanDual_of_invT
import Theorems.hex_a6.hex_62.Thm_GlobalTheory_MeanDual_of_mul
import Theorems.hex_66.hex_62.Thm_GlobalTheory_MeanDual_matInf_ext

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
theorem _root_.solution (g h : MatInf E j) : invT E j (g * h) = invT E j g * invT E j h := by
  apply matInf_ext
  intro w
  rw [of_invT, of_mul, of_mul, of_invT, of_invT, Matrix.mul_inv_rev, Matrix.transpose_mul]
end GlobalTheory.MeanDual
