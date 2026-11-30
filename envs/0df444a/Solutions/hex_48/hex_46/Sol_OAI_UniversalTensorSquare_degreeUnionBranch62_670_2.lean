-- Prove2me | solution 2 for OAI.UniversalTensorSquare.degreeUnionBranch62_670
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T16:43:35.381582+00:00
-- url     : https://prove2.me/submissions/0e194ff0-0546-49ac-992a-495f4d7d67ed

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_9a.hex_10.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_671
import Theorems.hex_17.hex_dd.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_672
import Theorems.hex_50.hex_b7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_673
import Theorems.hex_9e.hex_90.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_674
import Theorems.hex_7c.hex_3b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_675
import Theorems.hex_2a.hex_44.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_676
import Theorems.hex_b7.hex_9b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_677
import Theorems.hex_9a.hex_b5.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_678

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

lemma degreeUnionBranch62_670_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 10 29 10 degreeUnionState62_670 [10,11,12] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 2 ≤ a at ha
  change a ≤ 10 at hb
  change 29 ≤ 10*a at hn
  have hlo : 3 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_671
  · exact degreeUnionBranch62_672
  · exact degreeUnionBranch62_673
  · exact degreeUnionBranch62_674
  · exact degreeUnionBranch62_675
  · exact degreeUnionBranch62_676
  · exact degreeUnionBranch62_677
  · exact degreeUnionBranch62_678

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_670_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_670_oai
