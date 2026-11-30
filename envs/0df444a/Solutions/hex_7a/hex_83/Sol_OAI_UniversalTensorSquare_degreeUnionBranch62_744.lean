-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch62_744
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T12:06:05.206174+00:00
-- url     : https://prove2.me/submissions/d31eb106-65b7-43d3-9ca2-67b0e7297ecc

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_05.hex_b2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_745
import Theorems.hex_83.hex_74.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_746
import Theorems.hex_2c.hex_69.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_747
import Theorems.hex_28.hex_46.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_748
import Theorems.hex_bf.hex_88.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_753
import Theorems.hex_96.hex_cb.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_759
import Theorems.hex_bb.hex_be.Thm_OAI_UniversalTensorSquare_degreeUnionBranch62_767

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

lemma degreeUnionBranch62_744_oai : checkRegionPrefixes (quickResidual 8 13 degreeQs62 degreeTree62) 11 39 10 degreeUnionState62_744 [10,13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 10 at hb
  change 39 ≤ 11*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch62_745
  · exact degreeUnionBranch62_746
  · exact degreeUnionBranch62_747
  · exact degreeUnionBranch62_748
  · exact degreeUnionBranch62_753
  · exact degreeUnionBranch62_759
  · exact degreeUnionBranch62_767

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch62_744_oai := @OAI.UniversalTensorSquare.degreeUnionBranch62_744_oai
