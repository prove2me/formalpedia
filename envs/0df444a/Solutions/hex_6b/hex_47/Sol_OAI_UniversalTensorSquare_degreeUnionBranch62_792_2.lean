-- Prove2me | solution 2 for OAI.UniversalTensorSquare.degreeUnionBranch62_792
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T16:45:04.409172+00:00
-- url     : https://prove2.me/submissions/804ff082-937a-4d0b-a7be-61ee016cfbd7

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_36.hex_b2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_793
import Theorems.hex_64.hex_b2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_794
import Theorems.hex_58.hex_eb.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_795
import Theorems.hex_42.hex_de.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_796
import Theorems.hex_fc.hex_ca.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_797
import Theorems.hex_13.hex_dc.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_798
import Theorems.hex_bf.hex_7f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_799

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

lemma degreeUnionBranch62_792_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 29 9 degreeUnionState62_792 [9,11,13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 2 ≤ a at ha
  change a ≤ 9 at hb
  change 29 ≤ 10*a at hn
  have hlo : 3 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_793
  · exact degreeUnionBranch62_794
  · exact degreeUnionBranch62_795
  · exact degreeUnionBranch62_796
  · exact degreeUnionBranch62_797
  · exact degreeUnionBranch62_798
  · exact degreeUnionBranch62_799

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_792_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_792_oai
