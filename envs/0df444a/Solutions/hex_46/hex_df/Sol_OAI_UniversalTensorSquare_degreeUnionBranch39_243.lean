-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch39_243
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T02:00:25.485115+00:00
-- url     : https://prove2.me/submissions/fdbe101d-b744-41a6-9c8d-39dffe778b93

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves39
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 39. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch39_244 : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 8 25 4 degreeUnionState39_244 [4,10] = true := by
  decide +kernel

lemma degreeUnionBranch39_245 : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 8 24 5 degreeUnionState39_245 [5,10] = true := by
  decide +kernel

lemma degreeUnionBranch39_246 : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 8 23 6 degreeUnionState39_246 [6,10] = true := by
  decide +kernel

lemma degreeUnionBranch39_247 : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 8 22 7 degreeUnionState39_247 [7,10] = true := by
  decide +kernel

lemma degreeUnionBranch39_248 : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 8 21 8 degreeUnionState39_248 [8,10] = true := by
  decide +kernel

lemma degreeUnionBranch39_249 : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 8 20 9 degreeUnionState39_249 [9,10] = true := by
  decide +kernel

lemma degreeUnionBranch39_250 : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 8 19 10 degreeUnionState39_250 [10,10] = true := by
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
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions39
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 39. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch39_243_oai : checkRegionPrefixes (quickResidual 6 9 degreeQs39 degreeTree39) 9 29 10 degreeUnionState39_243 [10] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 10 at hb
  change 29 ≤ 9*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch39_244
  · exact degreeUnionBranch39_245
  · exact degreeUnionBranch39_246
  · exact degreeUnionBranch39_247
  · exact degreeUnionBranch39_248
  · exact degreeUnionBranch39_249
  · exact degreeUnionBranch39_250

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch39_243_oai := @OAI.UniversalTensorSquare.degreeUnionBranch39_243_oai
