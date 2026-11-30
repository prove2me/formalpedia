-- Prove2me | solution 1 for GlobalTheory.SizeLeafCheck.exponent_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:21:09.264575+00:00
-- url     : https://prove2.me/submissions/e8281eaf-ecb7-481e-8845-87f90a76a19f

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
theorem _root_.solution (O : FunData K Df) (C x b : ℝ) (hx : 1 < x) : ∃ CH : ℝ, LeafPol O C x CH b := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (O.pol C b) hx
  exact ⟨n, by unfold LeafPol; rw [Real.rpow_natCast]; exact hn.le⟩
end GlobalTheory.SizeLeafCheck
