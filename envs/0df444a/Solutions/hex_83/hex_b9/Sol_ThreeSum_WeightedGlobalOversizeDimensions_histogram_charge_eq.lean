-- Prove2me | solution 1 for ThreeSum.WeightedGlobalOversizeDimensions.histogram_charge_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:20:37.205823+00:00
-- url     : https://prove2.me/submissions/2396f683-37fb-4b6d-b304-c21475d9c86a

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_cf.hex_cc.Def_Submission_Weighted_Global_TernaryOversizeOverhead
import Definitions.hex_ff.hex_f2.Def_Submission_Weighted_Global_TernaryOversizeDimensions
import Theorems.hex_25.hex_3b.Thm_ThreeSum_Parameters_log_two_pos
import Theorems.hex_93.hex_68.Thm_ThreeSum_WeightedGlobalParameters_log_two_pos
import Theorems.hex_ad.hex_96.Thm_ThreeSum_WeightedGlobalPrincipalDimensions_output_log_pos


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalOversizeDimensions
open Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalCoverScale
open WeightedGlobalLocalParameters WeightedGlobalOversizePrime WeightedGlobalOversizeRates
open WeightedGlobalPrincipalDimensions WeightedGlobalDimensionBounds TernaryJointType
namespace ThreeSum.WeightedGlobalOversizeDimensions
theorem _root_.solution {K m : ℕ} (hm : 0 < m) :
    2*tableSlope K m (nativePrime K m)/Real.log (outputSize m : ℝ)=WeightedGlobalOversizeRates.histogramCharge K m := by
  unfold WeightedGlobalOversizeRates.histogramCharge tableSlope familyCharge outputRate nativeRate inflationRate
  have hLen : (fixedLength m : ℝ) ≠ 0 := by
    have hh : 0 < fixedLength m := by unfold fixedLength; positivity
    exact_mod_cast hh.ne'
  field_simp [output_log_pos hm |>.ne',hLen,log_two_pos.ne'] <;> ring
end ThreeSum.WeightedGlobalOversizeDimensions
