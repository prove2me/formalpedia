-- Prove2me | solution 1 for OAI.UniversalTensorSquare.degreeUnionBranch43_732
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-19T03:54:59.436692+00:00
-- url     : https://prove2.me/submissions/ba47dae4-d5c4-4b0c-aeae-3bc17eb9e89c

import Mathlib
import Definitions.hex_e4.hex_ee.Def_OAIQ259US021
import Definitions.hex_54.hex_41.Def_OAIQ259US022
import Theorems.hex_bd.hex_c8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_733
import Theorems.hex_7d.hex_5e.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_734
import Theorems.hex_8e.hex_ed.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_735
import Theorems.hex_22.hex_d3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_736
import Theorems.hex_fc.hex_6f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_737
import Theorems.hex_a7.hex_5f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_739
import Theorems.hex_74.hex_8b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_740
import Theorems.hex_18.hex_0e.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_741
import Theorems.hex_cc.hex_a2.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_742
import Theorems.hex_5f.hex_0b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_743
import Theorems.hex_c7.hex_88.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_744
import Theorems.hex_bb.hex_c7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_745
import Theorems.hex_c9.hex_d4.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_746
import Theorems.hex_51.hex_f8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_747
import Theorems.hex_fd.hex_5a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_748
import Theorems.hex_34.hex_3a.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_749
import Theorems.hex_35.hex_12.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_750
import Theorems.hex_ec.hex_39.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_751
import Theorems.hex_54.hex_b6.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_752
import Theorems.hex_69.hex_07.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_753
import Theorems.hex_85.hex_b3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_754
import Theorems.hex_0e.hex_e4.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_755
import Theorems.hex_37.hex_57.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_756
import Theorems.hex_f6.hex_0f.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_757
import Theorems.hex_b7.hex_83.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_758
import Theorems.hex_5f.hex_a8.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_759
import Theorems.hex_d7.hex_03.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_760
import Theorems.hex_3d.hex_ad.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_761
import Theorems.hex_2c.hex_e7.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_762
import Theorems.hex_26.hex_4d.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_763
import Theorems.hex_18.hex_8b.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_764
import Theorems.hex_3a.hex_12.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_765
import Theorems.hex_8c.hex_f3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_766
import Theorems.hex_45.hex_06.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_767
import Theorems.hex_a2.hex_c3.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_768
import Theorems.hex_63.hex_b6.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_769
import Theorems.hex_d1.hex_a5.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_770
import Theorems.hex_9d.hex_99.Thm_OAI_UniversalTensorSquare_degreeUnionBranch43_771

section
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeLeaves43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Leaves 43. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch43_738 : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 13 34 9 degreeUnionState43_738 [9] = true := by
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
-- module Solutions.OAIQ259_US.UniversalSquare_Finite_DegreeRegions43
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Degree Regions 43. -/

section

namespace UniversalTensorSquare

lemma degreeUnionBranch43_732_oai : checkRegionPrefixes (quickResidual 6 11 degreeQs43 degreeTree43) 14 43 42 degreeHalfRegions43 [] = true := by
  apply checkRegionPrefixes_step
  intro a ha hb hn
  change 3 ≤ a at ha
  change a ≤ 42 at hb
  change 43 ≤ 14*a at hn
  have hlo : 4 ≤ a := by omega
  interval_cases a
  · exact degreeUnionBranch43_733
  · exact degreeUnionBranch43_734
  · exact degreeUnionBranch43_735
  · exact degreeUnionBranch43_736
  · exact degreeUnionBranch43_737
  · exact degreeUnionBranch43_738
  · exact degreeUnionBranch43_739
  · exact degreeUnionBranch43_740
  · exact degreeUnionBranch43_741
  · exact degreeUnionBranch43_742
  · exact degreeUnionBranch43_743
  · exact degreeUnionBranch43_744
  · exact degreeUnionBranch43_745
  · exact degreeUnionBranch43_746
  · exact degreeUnionBranch43_747
  · exact degreeUnionBranch43_748
  · exact degreeUnionBranch43_749
  · exact degreeUnionBranch43_750
  · exact degreeUnionBranch43_751
  · exact degreeUnionBranch43_752
  · exact degreeUnionBranch43_753
  · exact degreeUnionBranch43_754
  · exact degreeUnionBranch43_755
  · exact degreeUnionBranch43_756
  · exact degreeUnionBranch43_757
  · exact degreeUnionBranch43_758
  · exact degreeUnionBranch43_759
  · exact degreeUnionBranch43_760
  · exact degreeUnionBranch43_761
  · exact degreeUnionBranch43_762
  · exact degreeUnionBranch43_763
  · exact degreeUnionBranch43_764
  · exact degreeUnionBranch43_765
  · exact degreeUnionBranch43_766
  · exact degreeUnionBranch43_767
  · exact degreeUnionBranch43_768
  · exact degreeUnionBranch43_769
  · exact degreeUnionBranch43_770
  · exact degreeUnionBranch43_771

end UniversalTensorSquare
end

end OAI
end

theorem solution : type_of% @OAI.UniversalTensorSquare.degreeUnionBranch43_732_oai := @OAI.UniversalTensorSquare.degreeUnionBranch43_732_oai
