-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_114
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T06:34:45.537954+00:00
-- url     : https://prove2.me/submissions/b3b4e635-9ea0-4211-9db9-19b11073703c

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_e6.hex_9f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_115
import Theorems.hex_8e.hex_d4.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_116
import Theorems.hex_15.hex_55.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_121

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

lemma degreeUnionBranch62_117 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 24 6 degreeUnionState62_117 [6,10,11,11] = true := by
  decide +kernel

lemma degreeUnionBranch62_118 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 23 7 degreeUnionState62_118 [7,10,11,11] = true := by
  decide +kernel

lemma degreeUnionBranch62_119 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 22 8 degreeUnionState62_119 [8,10,11,11] = true := by
  decide +kernel

lemma degreeUnionBranch62_120 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 8 21 9 degreeUnionState62_120 [9,10,11,11] = true := by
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

lemma degreeUnionBranch62_114_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 30 10 degreeUnionState62_114 [10,11,11] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 10 at hb
  change 30 ≤ 9*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_115
  · exact degreeUnionBranch62_116
  · exact degreeUnionBranch62_117
  · exact degreeUnionBranch62_118
  · exact degreeUnionBranch62_119
  · exact degreeUnionBranch62_120
  · exact degreeUnionBranch62_121

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_114_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_114_oai
