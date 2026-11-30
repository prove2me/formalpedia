-- Prove2me | solution 1 for GlobalTheory.SizeLeafCheck.ga_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:20:11.528126+00:00
-- url     : https://prove2.me/submissions/bdff1a22-dc39-431c-baa5-02249329fb72

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Indef Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.SizeLeafCheck
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.SizeLeafCheck
theorem _root_.solution (O : FunData K Df) {C C' : ℝ} (h : C ≤ C') : O.ga C ≤ O.ga C' := by
  unfold FunData.ga
  refine max_le_max (max_le_max (Nat.ceil_mono ?_) le_rfl) le_rfl
  have h1 : (0 : ℝ) ≤ (O.N : ℝ) ^ 3 := by positivity
  have h2 : (0 : ℝ) ≤ (O.nr : ℝ) ^ 7 := by positivity
  have h3 : (0 : ℝ) ≤ (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h h1, mul_le_mul_of_nonneg_right h h2, mul_le_mul_of_nonneg_right h h3]
end GlobalTheory.SizeLeafCheck
