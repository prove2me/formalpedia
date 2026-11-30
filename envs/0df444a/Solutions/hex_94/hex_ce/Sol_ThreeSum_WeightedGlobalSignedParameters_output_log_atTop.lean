-- Prove2me | solution 1 for ThreeSum.WeightedGlobalSignedParameters.output_log_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:16:06.502977+00:00
-- url     : https://prove2.me/submissions/1e13cb99-718d-41e5-acf7-c021387ef021

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d5.hex_a5.Def_Submission_Weighted_Global_TernarySignedPadding
import Definitions.hex_f2.hex_2f.Def_Submission_Weighted_Global_TernarySignedParameters
import Theorems.hex_25.hex_3b.Thm_ThreeSum_Parameters_log_two_pos
import Theorems.hex_80.hex_45.Thm_ThreeSum_WeightedGlobalEntropyRates_actual_output_rate
import Theorems.hex_f1.hex_ae.Thm_ThreeSum_WeightedGlobalOversizeRates_denominator_atTop
import Theorems.hex_18.hex_68.Thm_ThreeSum_WeightedGlobalParameters_Hpi_pos
import Theorems.hex_93.hex_68.Thm_ThreeSum_WeightedGlobalParameters_log_two_pos


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalSignedParameters
open Filter Real WeightedGlobalSignedPadding WeightedGlobalCoverScale WeightedGlobalOversizeOverhead
open WeightedGlobalOversizePrime WeightedGlobalEntropyRates WeightedGlobalLocalParameters
open WeightedGlobalOversizeRates WeightedGlobalParameters
open scoped Topology
namespace ThreeSum.WeightedGlobalSignedParameters
theorem _root_.solution :
    Tendsto (fun m => Real.log (outputSize m : ℝ)) atTop atTop := by
  have h := denominator_atTop.atTop_mul_pos Hpi_pos actual_output_rate
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  unfold outputRate
  have hlen : (fixedLength m : ℝ)≠0 := by
    have hp : 0<fixedLength m := by unfold fixedLength; positivity
    exact_mod_cast hp.ne'
  field_simp [hlen,log_two_pos.ne']
end ThreeSum.WeightedGlobalSignedParameters
