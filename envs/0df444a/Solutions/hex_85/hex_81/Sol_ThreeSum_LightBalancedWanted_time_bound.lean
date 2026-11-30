-- Prove2me | solution 1 for ThreeSum.LightBalancedWanted.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:35:51.951182+00:00
-- url     : https://prove2.me/submissions/31872084-2d86-44a6-b978-7fbcda05a6fa

import Definitions.hex_1c.hex_52.Def_Submission_ThreeSum_LightWantedSetup
import Definitions.hex_f4.hex_a0.Def_Submission_ThreeSum_LightBalancedWanted
import Theorems.hex_2c.hex_2c.Thm_ThreeSum_LightBalancedWanted_total_le_div
import Theorems.hex_92.hex_1e.Thm_ThreeSum_LightBalancedOffset_time_bound
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_1a.hex_1c.Thm_ThreeSum_LightKaratsuba_time_bound
import Theorems.hex_c0.hex_ad.Thm_ThreeSum_LightLocalKeyRow_time_bound
import Theorems.hex_fb.hex_62.Thm_ThreeSum_LightLocalKeys_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Definitions.hex_1b.hex_50.Def_WeightedCache3SUM_Alias_957e2f25efb6cbcf
import Theorems.hex_15.hex_52.Thm_ThreeSum_LightResidueHistogram_time_bound
import Theorems.hex_a4.hex_5b.Thm_ThreeSum_LightSourceBucketBuild_time_bound
import Theorems.hex_e5.hex_38.Thm_ThreeSum_LightSourceBucketFromHistogram_time_bound
import Theorems.hex_cf.hex_d7.Thm_ThreeSum_LightSourceBucketSetup_time_bound
import Theorems.hex_d7.hex_65.Thm_ThreeSum_LightSourceResidues_time_bound
import Theorems.hex_53.hex_af.Thm_ThreeSum_LightWantedJoin_time_bound
import Theorems.hex_b1.hex_c8.Thm_ThreeSum_LightWantedSetup_time_bound


set_option autoImplicit false
open ThreeSum ThreeSum.LightBalancedWanted
open Light WantedResidueKeys
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {lim : Limits}
namespace ThreeSum.LightBalancedWanted
theorem _root_.solution (M : ℕ) [NeZero M] (left right : ℕ → ℤ) (NL NR U : ℕ) :
    time M left right NL NR U ≤ LightOriginalOffset.time M NL NR U+
      2000*(NL+NR+M+NL*NR/M+1)*(Nat.log 2 (U+1)+Nat.log 2 (M+M+1)+1)+100 := by
  have hh := LightWantedSetup.time_bound M left right NL NR U M
    (LightOriginalOffset.selected M left right NL NR)
  have hc := total_le_div M left right NL NR
  calc
    time M left right NL NR U ≤ LightOriginalOffset.time M NL NR U+
      2000*(NL+NR+M+total M left right NL NR (LightOriginalOffset.selected M left right NL NR)+1)*
        (Nat.log 2 (U+1)+Nat.log 2 (M+M+1)+1)+100 := by unfold time; omega
    _ ≤ _ := by gcongr
end ThreeSum.LightBalancedWanted
