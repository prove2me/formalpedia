-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_602
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T11:16:09.277781+00:00
-- url     : https://prove2.me/submissions/f86c6f3b-bbbb-4edb-b9de-7984a6d4011b

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_7e.hex_25.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_603
import Theorems.hex_ab.hex_9c.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_604
import Theorems.hex_3b.hex_e4.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_605
import Theorems.hex_cb.hex_c3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_607
import Theorems.hex_49.hex_98.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_613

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

lemma degreeUnionBranch62_606 : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 34 7 degreeUnionState62_606 [7,9,12] = true := by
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

lemma degreeUnionBranch62_602_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 41 9 degreeUnionState62_602 [9,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 9 at hb
  change 41 ≤ 11*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_603
  · exact degreeUnionBranch62_604
  · exact degreeUnionBranch62_605
  · exact degreeUnionBranch62_606
  · exact degreeUnionBranch62_607
  · exact degreeUnionBranch62_613

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_602_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_602_oai
