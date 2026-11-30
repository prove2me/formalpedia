-- Prove2me | solution 1 for ThreeSum.LightColorBands.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:43:06.732556+00:00
-- url     : https://prove2.me/submissions/4c4874e9-1e97-4a73-b75e-498f4d592235

import Definitions.hex_0a.hex_bc.Def_Submission_ThreeSum_LightColorClasses
import Definitions.hex_01.hex_78.Def_Submission_ThreeSum_ColorBandBounds
import Definitions.hex_76.hex_b1.Def_Submission_ThreeSum_LightColorBands
import Theorems.hex_5f.hex_9d.Thm_ThreeSum_LightBandEnumeration_time_bound
import Theorems.hex_42.hex_0f.Thm_ThreeSum_LightBandPartition_time_bound
import Definitions.hex_4d.hex_29.Def_WeightedCache3SUM_Alias_2186ec26acc49293
import Theorems.hex_d2.hex_69.Thm_ThreeSum_LightColorArray_time_bound
import Theorems.hex_f3.hex_64.Thm_ThreeSum_LightColorClasses_time_bound
import Theorems.hex_c0.hex_b7.Thm_ThreeSum_LightColorIndex_time_bound
import Theorems.hex_1a.hex_1c.Thm_ThreeSum_LightKaratsuba_time_bound
import Theorems.hex_e6.hex_54.Thm_ThreeSum_LightNormalize_time_bound
import Theorems.hex_80.hex_d3.Thm_ThreeSum_LightSmallDivide_time_bound
import Theorems.hex_00.hex_1c.Thm_ThreeSum_LightSortedBands_time_bound


set_option autoImplicit false
open ThreeSum ThreeSum.LightColorBands
open Light ColorClassLists
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightColorBands
theorem _root_.solution (W n g : ℕ) :
    time W n g ≤ 1200*(W+1)*(n+1)+ColorBandBounds.time n g+300 := by
  have h := LightColorClasses.time_bound W n
  unfold time
  omega
end ThreeSum.LightColorBands
