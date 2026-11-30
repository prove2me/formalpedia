-- Prove2me | solution 1 for ThreeSum.LightDeletedTwoSum.flag_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:40:23.165245+00:00
-- url     : https://prove2.me/submissions/a6343127-0157-4f52-9d35-36a03ecde2b0

import Definitions.hex_60.hex_6a.Def_Submission_ThreeSum_LightColoredTwoSum
import Definitions.hex_2a.hex_2b.Def_Submission_ThreeSum_LightOriginalBucketFilter
import Definitions.hex_c6.hex_0d.Def_Submission_ThreeSum_LightDeletedTwoSum
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_12.hex_80.Thm_ThreeSum_LightColoredTwoSum_flag_zero
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_19.hex_2b.Thm_ThreeSum_LightOriginalBucketFilter_bad_zero
import Theorems.hex_09.hex_41.Thm_ThreeSum_LightOriginalBucketFilter_good_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.LightColoredTwoSum.flag_zero
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightOriginalBucketFilter.bad_zero
attribute [local simp] ThreeSum.LightOriginalBucketFilter.good_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightDeletedTwoSum
open Light ThreeSum.LightSubsetAddress
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace ThreeSum.LightDeletedTwoSum
theorem _root_.solution (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN : ℕ) (sign : ℤ) :
    flag ids values scan target targetN scanN 0 sign=0 := by simp [flag,Hit]
end ThreeSum.LightDeletedTwoSum
