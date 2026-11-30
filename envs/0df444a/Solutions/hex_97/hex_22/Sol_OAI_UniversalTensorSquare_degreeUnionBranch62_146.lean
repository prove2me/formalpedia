-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_146
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T07:30:18.709458+00:00
-- url     : https://prove2.me/submissions/2bf44cf1-fda8-4433-9095-733cc2e231fd

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 62. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_147 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 30 4 degreeUnionState62_147 [4,8,8,12] = true := by
  decide +kernel

lemma degreeUnionBranch62_148 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 29 5 degreeUnionState62_148 [5,8,8,12] = true := by
  decide +kernel

lemma degreeUnionBranch62_149 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 28 6 degreeUnionState62_149 [6,8,8,12] = true := by
  decide +kernel

lemma degreeUnionBranch62_150 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 27 7 degreeUnionState62_150 [7,8,8,12] = true := by
  decide +kernel

end UniversalTensorSquare
end

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_151 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 26 8 degreeUnionState62_151 [8,8,8,12] = true := by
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
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions62
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 62. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_146_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 34 8 degreeUnionState62_146 [8,8,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 8 at hb
  change 34 ≤ 9*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_147
  · exact degreeUnionBranch62_148
  · exact degreeUnionBranch62_149
  · exact degreeUnionBranch62_150
  · exact degreeUnionBranch62_151

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_146_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_146_oai
