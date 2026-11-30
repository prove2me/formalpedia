-- Prove2me | solution 1 for GlobalTheory.SizeLeafCheck.le_ga
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:20:13.060752+00:00
-- url     : https://prove2.me/submissions/94f69fe7-5f87-4ffb-b2a9-e3ed81e65f38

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
theorem _root_.solution (O : FunData K Df) {C : ℝ} (hC : 0 ≤ C) : C * (O.N : ℝ) ^ 3 ≤ O.ga C := by
  have h2 : (0 : ℝ) ≤ C * (O.nr : ℝ) ^ 7 := by positivity
  have h3 : (0 : ℝ) ≤ C * (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ) := by positivity
  have h := Nat.le_ceil (C * (O.N : ℝ) ^ 3 + C * (O.nr : ℝ) ^ 7 + C * (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ))
  have h' : (⌈C * (O.N : ℝ) ^ 3 + C * (O.nr : ℝ) ^ 7 + C * (O.nr : ℝ) ^ 3 * Real.sqrt (O.Lc : ℝ)⌉₊ : ℝ) ≤ O.ga C := by
    unfold FunData.ga
    exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  linarith
end GlobalTheory.SizeLeafCheck
