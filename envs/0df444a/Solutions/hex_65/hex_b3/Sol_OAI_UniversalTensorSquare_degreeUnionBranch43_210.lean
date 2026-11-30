-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_210
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T02:25:31.325202+00:00
-- url     : https://prove2.me/submissions/f19c4f57-2dcc-49d3-83ca-f636e5c2e137

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_33.hex_eb.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_211
import Theorems.hex_50.hex_e3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_212
import Theorems.hex_56.hex_16.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_213
import Theorems.hex_a9.hex_73.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_214
import Theorems.hex_76.hex_63.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_215
import Theorems.hex_b0.hex_b8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_216
import Theorems.hex_7c.hex_df.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_217
import Theorems.hex_ec.hex_8f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_218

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
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 43. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch43_210_oai : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 8 32 11 degreeUnionState43_210 [11] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 4 ≤ a at ha
  change a ≤ 11 at hb
  change 32 ≤ 8*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch43_211
  · exact degreeUnionBranch43_212
  · exact degreeUnionBranch43_213
  · exact degreeUnionBranch43_214
  · exact degreeUnionBranch43_215
  · exact degreeUnionBranch43_216
  · exact degreeUnionBranch43_217
  · exact degreeUnionBranch43_218

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch43_210_oai := @OAI.UniversalTensorSquare.degreeUnionBranch43_210_oai
