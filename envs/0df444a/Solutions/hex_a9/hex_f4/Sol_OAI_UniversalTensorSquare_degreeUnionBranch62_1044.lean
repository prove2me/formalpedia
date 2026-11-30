-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_1044
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T05:14:46.294272+00:00
-- url     : https://prove2.me/submissions/049d637e-4bbd-4db1-bb77-d21f059f5278

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_be.hex_cf.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1045
import Theorems.hex_21.hex_a3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1046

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

lemma degreeUnionBranch62_1047 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 27 5 degreeUnionState62_1047 [5,8,10,12] = true := by
  decide +kernel

end UniversalTensorSquare
end

section

namespace UniversalTensorSquare

lemma degreeUnionBranch62_1048 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 26 6 degreeUnionState62_1048 [6,8,10,12] = true := by
  decide +kernel

lemma degreeUnionBranch62_1049 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 25 7 degreeUnionState62_1049 [7,8,10,12] = true := by
  decide +kernel

lemma degreeUnionBranch62_1050 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 24 8 degreeUnionState62_1050 [8,8,10,12] = true := by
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

lemma degreeUnionBranch62_1044_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 32 8 degreeUnionState62_1044 [8,10,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 2 ≤ a at ha
  change a ≤ 8 at hb
  change 32 ≤ 11*a at hn
  have hlo : 3 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_1045
  · exact degreeUnionBranch62_1046
  · exact degreeUnionBranch62_1047
  · exact degreeUnionBranch62_1048
  · exact degreeUnionBranch62_1049
  · exact degreeUnionBranch62_1050

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1044_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1044_oai
