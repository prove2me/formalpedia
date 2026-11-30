-- Prove2me | solution 2 for OAI.UniversalTensorSquare.degreeUnionBranch62_1088
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T16:42:40.268193+00:00
-- url     : https://prove2.me/submissions/12f78ae0-2d94-4dfd-ae01-bbe26c079b53

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_e4.hex_bd.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1089
import Theorems.hex_85.hex_18.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1090
import Theorems.hex_e1.hex_70.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1091
import Theorems.hex_06.hex_2f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1092
import Theorems.hex_c3.hex_8a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1093
import Theorems.hex_aa.hex_98.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1094
import Theorems.hex_1b.hex_05.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1095
import Theorems.hex_a0.hex_f8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1096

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

lemma degreeUnionBranch62_1088_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 29 10 degreeUnionState62_1088 [10,11,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 2 ≤ a at ha
  change a ≤ 10 at hb
  change 29 ≤ 11*a at hn
  have hlo : 3 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_1089
  · exact degreeUnionBranch62_1090
  · exact degreeUnionBranch62_1091
  · exact degreeUnionBranch62_1092
  · exact degreeUnionBranch62_1093
  · exact degreeUnionBranch62_1094
  · exact degreeUnionBranch62_1095
  · exact degreeUnionBranch62_1096

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1088_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1088_oai
