-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_394
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T10:48:47.225113+00:00
-- url     : https://prove2.me/submissions/3dbe6593-ba18-49ad-a407-adad52c97226

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_80.hex_0b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_395
import Theorems.hex_c4.hex_4a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_396
import Theorems.hex_87.hex_2b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_397
import Theorems.hex_31.hex_47.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_405
import Theorems.hex_33.hex_da.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_420
import Theorems.hex_31.hex_e7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_442
import Theorems.hex_34.hex_7e.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_465
import Theorems.hex_38.hex_cf.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_483
import Theorems.hex_25.hex_a7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_497
import Theorems.hex_ba.hex_a4.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_498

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

lemma degreeUnionBranch62_394_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 48 14 degreeUnionState62_394 [14] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 4 ≤ a at ha
  change a ≤ 14 at hb
  change 48 ≤ 11*a at hn
  have hlo : 5 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_395
  · exact degreeUnionBranch62_396
  · exact degreeUnionBranch62_397
  · exact degreeUnionBranch62_405
  · exact degreeUnionBranch62_420
  · exact degreeUnionBranch62_442
  · exact degreeUnionBranch62_465
  · exact degreeUnionBranch62_483
  · exact degreeUnionBranch62_497
  · exact degreeUnionBranch62_498

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_394_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_394_oai
