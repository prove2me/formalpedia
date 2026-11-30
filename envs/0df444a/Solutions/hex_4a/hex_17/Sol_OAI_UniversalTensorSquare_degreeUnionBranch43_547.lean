-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_547
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T03:20:38.750212+00:00
-- url     : https://prove2.me/submissions/9bcb423e-a597-4fbe-bc00-77ed36decc4f

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 43. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch43_548 : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 9 30 4 degreeUnionState43_548 [4,9] = true := by
  decide +kernel

lemma degreeUnionBranch43_549 : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 9 29 5 degreeUnionState43_549 [5,9] = true := by
  decide +kernel

lemma degreeUnionBranch43_550 : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 9 28 6 degreeUnionState43_550 [6,9] = true := by
  decide +kernel

end UniversalTensorSquare
end

section

namespace UniversalTensorSquare

lemma degreeUnionBranch43_551 : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 9 27 7 degreeUnionState43_551 [7,9] = true := by
  decide +kernel

lemma degreeUnionBranch43_552 : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 9 26 8 degreeUnionState43_552 [8,9] = true := by
  decide +kernel

lemma degreeUnionBranch43_553 : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 9 25 9 degreeUnionState43_553 [9,9] = true := by
  decide +kernel

end UniversalTensorSquare
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Support_SplitUnionRowChecker
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Split Union Row Checker. -/

section

namespace UniversalTensorSquare

lemma checkRegionPrefixes_step (P : List ℕ → Bool) (k n upper : ℕ)
    (regions : List PrefixRegion) (pref : List ℕ)
    (hc : ∀ a, max 1 (n/(k+1)) ≤ a → a ≤ min n upper → n ≤ (k+1)*a →
      checkRegionPrefixes P k (n-a) a
        (nextRegions a (liveRegions (k+1) n upper regions)) (a::pref) = true) :
    checkRegionPrefixes P (k+1) n upper regions pref = true := by
  rw [checkRegionPrefixes]
  split_ifs with hnone
  · rfl
  · apply List.all_eq_true.mpr
    intro a ha
    have ha' := List.mem_range'_1.mp ha
    split_ifs with hn
    · apply hc a ha'.1 ?_ hn
      omega
    · rfl

end UniversalTensorSquare
end

end OAI
end

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 43. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch43_547_oai : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 10 34 9 degreeUnionState43_547 [9] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 9 at hb
  change 34 ≤ 10*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch43_548
  · exact degreeUnionBranch43_549
  · exact degreeUnionBranch43_550
  · exact degreeUnionBranch43_551
  · exact degreeUnionBranch43_552
  · exact degreeUnionBranch43_553

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch43_547_oai := @OAI.UniversalTensorSquare.degreeUnionBranch43_547_oai
