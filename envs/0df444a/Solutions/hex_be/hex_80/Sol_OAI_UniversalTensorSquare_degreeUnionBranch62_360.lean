-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_360
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T09:37:35.70963+00:00
-- url     : https://prove2.me/submissions/16b09636-35ff-491d-be82-de5de9c4249a

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_b3.hex_20.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_361
import Theorems.hex_91.hex_af.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_362
import Theorems.hex_32.hex_f7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_363
import Theorems.hex_3b.hex_52.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_364
import Theorems.hex_59.hex_1f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_369
import Theorems.hex_30.hex_06.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_376
import Theorems.hex_17.hex_d2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_377
import Theorems.hex_64.hex_65.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_378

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

lemma degreeUnionBranch62_375 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 28 9 degreeUnionState62_375 [9,12,13] = true := by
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

lemma degreeUnionBranch62_360_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 37 12 degreeUnionState62_360 [12,13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 12 at hb
  change 37 ≤ 10*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_361
  · exact degreeUnionBranch62_362
  · exact degreeUnionBranch62_363
  · exact degreeUnionBranch62_364
  · exact degreeUnionBranch62_369
  · exact degreeUnionBranch62_375
  · exact degreeUnionBranch62_376
  · exact degreeUnionBranch62_377
  · exact degreeUnionBranch62_378

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_360_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_360_oai
