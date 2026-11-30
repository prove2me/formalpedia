-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_225
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T08:10:13.626184+00:00
-- url     : https://prove2.me/submissions/a31b57cc-ca53-46c7-8dd5-ec6dd5bde492

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_ff.hex_01.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_226
import Theorems.hex_a3.hex_36.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_227
import Theorems.hex_05.hex_0f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_228
import Theorems.hex_20.hex_a3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_229
import Theorems.hex_44.hex_a6.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_230
import Theorems.hex_a9.hex_90.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_231
import Theorems.hex_b6.hex_97.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_232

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

lemma degreeUnionBranch62_225_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 9 29 10 degreeUnionState62_225 [10,11,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 10 at hb
  change 29 ≤ 9*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_226
  · exact degreeUnionBranch62_227
  · exact degreeUnionBranch62_228
  · exact degreeUnionBranch62_229
  · exact degreeUnionBranch62_230
  · exact degreeUnionBranch62_231
  · exact degreeUnionBranch62_232

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_225_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_225_oai
