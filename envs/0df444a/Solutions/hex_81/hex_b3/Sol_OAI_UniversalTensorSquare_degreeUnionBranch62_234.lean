-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_234
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T08:22:33.791179+00:00
-- url     : https://prove2.me/submissions/d4883cdb-a728-4aaf-8ace-7bc33cec6d00

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_58.hex_f2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_235
import Theorems.hex_42.hex_32.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_236
import Theorems.hex_d6.hex_ab.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_237
import Theorems.hex_fd.hex_0e.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_238
import Theorems.hex_ce.hex_75.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_243
import Theorems.hex_b5.hex_43.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_249
import Theorems.hex_04.hex_5d.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_256
import Theorems.hex_8b.hex_4a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_257
import Theorems.hex_aa.hex_be.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_258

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

lemma degreeUnionBranch62_234_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 38 12 degreeUnionState62_234 [12,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 12 at hb
  change 38 ≤ 10*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_235
  · exact degreeUnionBranch62_236
  · exact degreeUnionBranch62_237
  · exact degreeUnionBranch62_238
  · exact degreeUnionBranch62_243
  · exact degreeUnionBranch62_249
  · exact degreeUnionBranch62_256
  · exact degreeUnionBranch62_257
  · exact degreeUnionBranch62_258

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_234_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_234_oai
