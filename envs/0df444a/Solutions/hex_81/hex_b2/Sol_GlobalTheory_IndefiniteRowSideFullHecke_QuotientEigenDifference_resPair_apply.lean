-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.resPair_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:26:12.339829+00:00
-- url     : https://prove2.me/submissions/bbb98cba-7077-460d-ba74-ae798bd89bbf

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
noncomputable section
variable {C : Type} [Field C] {w : Valuation C ℝ≥0}
namespace GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
theorem _root_.solution (a : Bool → w.valuationSubring) (r : ℕ) (x y : Bool → Fin r → C) :
    resPair a r x y =
      ∑ i, (x true i * y true i - x false i * y false i) / ((a true : C) - a false) := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference
