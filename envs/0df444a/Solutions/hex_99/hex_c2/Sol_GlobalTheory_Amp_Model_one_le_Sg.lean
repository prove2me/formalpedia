-- Prove2me | solution 1 for GlobalTheory.Amp.Model.one_le_Sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:25:41.015907+00:00
-- url     : https://prove2.me/submissions/d5e72103-d52d-496b-b86d-b1add74eae85

import Mathlib
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Model
namespace GlobalTheory.Amp.Model
theorem _root_.solution (k r : ℕ) (z) (x : Mat k r) : 1 ≤ Sg k r z x := by
  unfold Sg; rw [Finset.le_fold_max]; exact Or.inl le_rfl
end GlobalTheory.Amp.Model
