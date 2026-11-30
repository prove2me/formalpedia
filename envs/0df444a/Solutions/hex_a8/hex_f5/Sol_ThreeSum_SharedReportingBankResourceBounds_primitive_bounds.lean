-- Prove2me | solution 1 for ThreeSum.SharedReportingBankResourceBounds.primitive_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:26:06.671548+00:00
-- url     : https://prove2.me/submissions/7fa5d5b6-2d04-4cd2-8731-b1158e357c32

import Definitions.hex_e3.hex_f3.Def_Submission_ThreeSum_SharedReportingBankResourceBounds
import Definitions.hex_c7.hex_1e.Def_Submission_ThreeSum_LightLocalCoverMagnitude
import Definitions.hex_39.hex_b0.Def_Submission_ThreeSum_SharedReportingBankResourceBoundsScales
import Theorems.hex_18.hex_96.Thm_ThreeSum_LightScales_blockCount_le
import Theorems.hex_a3.hex_7b.Thm_ThreeSum_LightScales_microHalf_le_self
import Theorems.hex_18.hex_6d.Thm_ThreeSum_LightScales_totalSize_le_self


set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankResourceBounds
open Scales Light SubsetAddress SharedReportingBankLayout SharedReportingBankHeader
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace ThreeSum.SharedReportingBankResourceBounds
theorem _root_.solution (n : ℕ) :
    half n ≤ inputBits n ∧ blocks n ≤ 20*inputBits n ∧
    2*half n*blocks n ≤ inputBits n ∧
    width (half n) (blocks n) ≤ 256*inputBits n := by
  have hh := LightScales.microHalf_le_self (inputBits n)
  have hj := LightScales.blockCount_le (inputBits n)
  have ht := LightScales.totalSize_le_self (inputBits n)
  change blocks n*(2*half n) ≤ inputBits n at ht
  refine ⟨hh,hj,by nlinarith,?_⟩
  unfold width localWidth
  nlinarith
end ThreeSum.SharedReportingBankResourceBounds
