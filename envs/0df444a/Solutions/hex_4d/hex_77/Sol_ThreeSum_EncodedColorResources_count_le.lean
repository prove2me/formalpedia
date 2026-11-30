-- Prove2me | solution 1 for ThreeSum.EncodedColorResources.count_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:53:44.834128+00:00
-- url     : https://prove2.me/submissions/0ca1fd54-5b53-46f9-9c92-8e264cba4920

import Definitions.hex_5a.hex_fe.Def_Submission_ThreeSum_EncodedColorResourceScale
import Definitions.hex_9e.hex_a8.Def_Submission_ThreeSum_LightEncodedColorPrimeHost
import Definitions.hex_0b.hex_0b.Def_Submission_ThreeSum_EncodedColorPipelineData
import Definitions.hex_b9.hex_15.Def_Submission_ThreeSum_EncodedColorPrimeResources
import Theorems.hex_70.hex_9d.Thm_ThreeSum_ColorBandBounds_count_le
import Theorems.hex_3e.hex_79.Thm_ThreeSum_EncodedColorPrimeCosts_count_le
import Theorems.hex_e3.hex_af.Thm_ThreeSum_EncodedColorResources_scale_bounds
import Theorems.hex_e1.hex_46.Thm_ThreeSum_LightBandRawAResources_count_le
import Theorems.hex_f1.hex_68.Thm_ThreeSum_LightHistogram_count_le
import Theorems.hex_03.hex_f6.Thm_ThreeSum_LightSourceRowScan_count_le
import Theorems.hex_d0.hex_ac.Thm_ThreeSum_ModuloCounts_count_le
import Theorems.hex_ce.hex_d9.Thm_ThreeSum_SharedReportingBankResourceBounds_count_le


set_option autoImplicit false
open ThreeSum ThreeSum.EncodedColorResources
open Scales BandScales ArithmeticStageBounds StageBounds GlobalEncoding LocalCoverBounds
open EncodedColorLayout KaratsubaInterface
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000
namespace ThreeSum.EncodedColorResources
theorem _root_.solution (n : ℕ) : ColorBandBounds.count n (bandSize n) ≤ 3*(scale n)^2 := by
  have hn : n ≤ scale n := by have h := (scale_bounds n).2.1; omega
  exact (LightBandRawAResources.count_le n (bandSize n)).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hn 2))
end ThreeSum.EncodedColorResources
