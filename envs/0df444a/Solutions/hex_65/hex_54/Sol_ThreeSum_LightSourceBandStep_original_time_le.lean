-- Prove2me | solution 1 for ThreeSum.LightSourceBandStep.original_time_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:21:30.983365+00:00
-- url     : https://prove2.me/submissions/441c3926-e03f-46fc-8a63-bf4a12adee48

import Definitions.hex_86.hex_7f.Def_Submission_ThreeSum_SourceBandData
import Definitions.hex_46.hex_9f.Def_Submission_ThreeSum_LightSourceBandStep
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_33.hex_8a.Thm_ThreeSum_LightBlockSourceHashes_time_bound
import Theorems.hex_4a.hex_19.Thm_ThreeSum_LightDownsetSize_time_bound
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Theorems.hex_e5.hex_38.Thm_ThreeSum_LightSourceBucketFromHistogram_time_bound
import Theorems.hex_fb.hex_96.Thm_ThreeSum_LightSourceBucketOriginal_time_bound
import Theorems.hex_cd.hex_31.Thm_ThreeSum_LightSourceBuild_time_bound
import Theorems.hex_da.hex_e8.Thm_ThreeSum_LightSourceGather_time_bound
import Theorems.hex_62.hex_1f.Thm_ThreeSum_LightSourceHistogram_time_bound
import Theorems.hex_d7.hex_65.Thm_ThreeSum_LightSourceResidues_time_bound
import Theorems.hex_24.hex_e2.Thm_ThreeSum_LightSourceRetainedStages_time_bound
import Theorems.hex_49.hex_a4.Thm_ThreeSum_LightSourceStages_time_bound
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Theorems.hex_7e.hex_b4.Thm_ThreeSum_LightZetaBatch_time_bound
import Theorems.hex_7a.hex_d1.Thm_ThreeSum_LightZetaCell_time_bound
import Definitions.hex_9d.hex_6e.Def_WeightedCache3SUM_Alias_223d9caf4e7f660b
import Definitions.hex_2f.hex_5f.Def_WeightedCache3SUM_Alias_c2a1891cab57c5b2
import Theorems.hex_eb.hex_cd.Thm_ThreeSum_SourceBandLayout_len_le_cap


set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceBandStep
open Light BandPartition SourceBandLayout
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightSourceBandStep
theorem _root_.solution (n g p m U D i : ℕ) :
    LightSourceBucketOriginal.time (len n g i) p m U D ≤ charge n g p m U D := by
  have ht := LightSourceBucketOriginal.time_bound (len n g i) p m U D
  apply ht.trans
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 498 (len_le_cap n g i))) (233*m)) 333
end ThreeSum.LightSourceBandStep
