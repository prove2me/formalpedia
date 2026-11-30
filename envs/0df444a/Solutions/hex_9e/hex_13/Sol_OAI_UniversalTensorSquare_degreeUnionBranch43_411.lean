-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_411
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T03:02:49.347734+00:00
-- url     : https://prove2.me/submissions/78794ec4-df70-4039-92a8-ee052f3c8dfa

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_67.hex_3d.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_412
import Theorems.hex_33.hex_e6.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_413
import Theorems.hex_1f.hex_f6.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_414
import Theorems.hex_df.hex_91.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_415
import Theorems.hex_64.hex_1f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_416
import Theorems.hex_da.hex_d5.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_417
import Theorems.hex_8b.hex_1a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_418
import Theorems.hex_ca.hex_3e.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_419
import Theorems.hex_17.hex_c6.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_420
import Theorems.hex_ab.hex_e5.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_421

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

lemma degreeUnionBranch43_411_oai : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 9 30 13 degreeUnionState43_411 [13] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 13 at hb
  change 30 ≤ 9*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch43_412
  · exact degreeUnionBranch43_413
  · exact degreeUnionBranch43_414
  · exact degreeUnionBranch43_415
  · exact degreeUnionBranch43_416
  · exact degreeUnionBranch43_417
  · exact degreeUnionBranch43_418
  · exact degreeUnionBranch43_419
  · exact degreeUnionBranch43_420
  · exact degreeUnionBranch43_421

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch43_411_oai := @OAI.UniversalTensorSquare.degreeUnionBranch43_411_oai
