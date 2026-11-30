-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_1214
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T06:38:48.242048+00:00
-- url     : https://prove2.me/submissions/b7bb9ecc-ce2a-432e-892a-670524c2d1e9

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_63.hex_8a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1215
import Theorems.hex_65.hex_90.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1216
import Theorems.hex_24.hex_07.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_1217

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

lemma degreeUnionBranch62_1218 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 23 6 degreeUnionState62_1218 [6,8,12,13] = true := by
  decide +kernel

lemma degreeUnionBranch62_1219 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 22 7 degreeUnionState62_1219 [7,8,12,13] = true := by
  decide +kernel

lemma degreeUnionBranch62_1220 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 21 8 degreeUnionState62_1220 [8,8,12,13] = true := by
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

lemma degreeUnionBranch62_1214_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 29 8 degreeUnionState62_1214 [8,12,13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 2 ≤ a at ha
  change a ≤ 8 at hb
  change 29 ≤ 11*a at hn
  have hlo : 3 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_1215
  · exact degreeUnionBranch62_1216
  · exact degreeUnionBranch62_1217
  · exact degreeUnionBranch62_1218
  · exact degreeUnionBranch62_1219
  · exact degreeUnionBranch62_1220

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_1214_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_1214_oai
