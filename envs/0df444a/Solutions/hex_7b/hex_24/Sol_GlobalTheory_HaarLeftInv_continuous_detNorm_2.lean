-- Prove2me | solution 2 for GlobalTheory.HaarLeftInv.continuous_detNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:39.20563+00:00
-- url     : https://prove2.me/submissions/718e67f1-d7b3-4199-90bf-d30e0aad1cae

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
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
open GlobalTheory GlobalTheory.HaarLeftInv
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
theorem solution :
    Continuous (fun x : InfinitePlace E → Fin j → Fin j → ℂ => detNorm E j x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold InfinitePlace; try unfold detNorm; first | fun_prop | continuity | measurability | simp_all | aesop)
