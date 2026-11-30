-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_29
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T02:40:54.643952+00:00
-- url     : https://prove2.me/submissions/7b48ef35-5a11-48d5-92c3-0c1bf95b40b4

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_4d.hex_25.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_30
import Theorems.hex_c0.hex_7b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_31
import Theorems.hex_d2.hex_39.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_32
import Theorems.hex_0c.hex_86.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_33
import Theorems.hex_69.hex_f4.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_34
import Theorems.hex_20.hex_88.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_35
import Theorems.hex_dd.hex_5a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_36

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

lemma degreeUnionBranch43_29_oai : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 7 32 11 degreeUnionState43_29 [11] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 4 ≤ a at ha
  change a ≤ 11 at hb
  change 32 ≤ 7*a at hn
  have hlo : 5 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch43_30
  · exact degreeUnionBranch43_31
  · exact degreeUnionBranch43_32
  · exact degreeUnionBranch43_33
  · exact degreeUnionBranch43_34
  · exact degreeUnionBranch43_35
  · exact degreeUnionBranch43_36

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch43_29_oai := @OAI.UniversalTensorSquare.degreeUnionBranch43_29_oai
