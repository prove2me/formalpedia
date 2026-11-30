-- Prove2me | solution 1 for GlobalTheory.SizeLeafCheck.weight_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:21:14.334464+00:00
-- url     : https://prove2.me/submissions/4fb5c5b0-e8d8-4df5-8406-eb9597c40b33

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
theorem _root_.solution (O : FunData K Df) (C b : ℝ) : ¬ LeafWt { O with Bw := 0 } C b := by
  rintro ⟨h, -⟩
  exact absurd h (by norm_num)
end GlobalTheory.SizeLeafCheck
