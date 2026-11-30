-- Prove2me | solution 1 for GlobalTheory.FlagFrame.stepIdx_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:04:02.16996+00:00
-- url     : https://prove2.me/submissions/5ed420c0-5387-4f11-ac4c-822110493957

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution (i : Fin n) : Function.Injective (stepIdx i) := by
  rintro (a | a) (b | b) hab
  · exact congrArg _ (Fin.castLE_injective i.2.le hab)
  · exact absurd (congrArg Fin.val hab) a.2.ne
  · exact absurd (congrArg Fin.val hab) b.2.ne'
  · rfl
end GlobalTheory.FlagFrame
