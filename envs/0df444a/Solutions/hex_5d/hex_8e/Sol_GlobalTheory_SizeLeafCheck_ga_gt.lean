-- Prove2me | solution 1 for GlobalTheory.SizeLeafCheck.ga_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:21:10.29679+00:00
-- url     : https://prove2.me/submissions/0f2fda37-b714-479e-8be4-c2c9fea8ce46

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
import Theorems.hex_a6.hex_6f.Thm_GlobalTheory_SizeLeafCheck_le_ga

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
theorem _root_.solution (O : FunData K Df) (hN : 1 ≤ O.N) (b C : ℝ) (hC : 0 ≤ C) (hb : b < C) : b < O.ga C := by
  have h := le_ga O hC
  have h1 : (1 : ℝ) ≤ (O.N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN)
  nlinarith
end GlobalTheory.SizeLeafCheck
