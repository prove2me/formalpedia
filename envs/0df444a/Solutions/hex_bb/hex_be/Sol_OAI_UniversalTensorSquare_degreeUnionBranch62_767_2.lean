-- Prove2me | solution 2 for OAI.UniversalTensorSquare.degreeUnionBranch62_767
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T16:44:56.876735+00:00
-- url     : https://prove2.me/submissions/37a3a666-91fd-4927-9b8a-433b5fafef4f

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_a7.hex_89.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_768
import Theorems.hex_3c.hex_57.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_769
import Theorems.hex_0b.hex_9d.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_770
import Theorems.hex_e4.hex_b2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_771
import Theorems.hex_73.hex_59.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_772
import Theorems.hex_64.hex_47.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_773
import Theorems.hex_ee.hex_33.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_774
import Theorems.hex_18.hex_61.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_775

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

lemma degreeUnionBranch62_767_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 29 10 degreeUnionState62_767 [10,10,13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 2 ≤ a at ha
  change a ≤ 10 at hb
  change 29 ≤ 10*a at hn
  have hlo : 3 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_768
  · exact degreeUnionBranch62_769
  · exact degreeUnionBranch62_770
  · exact degreeUnionBranch62_771
  · exact degreeUnionBranch62_772
  · exact degreeUnionBranch62_773
  · exact degreeUnionBranch62_774
  · exact degreeUnionBranch62_775

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_767_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_767_oai
