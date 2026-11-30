-- Prove2me | solution 1 for ThreeSum.WeightedGlobalPrincipalDimensions.incidence_charge_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:03:12.286297+00:00
-- url     : https://prove2.me/submissions/af06991b-15c8-4882-93e4-6ab4b83a8c84

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_bf.hex_b2.Def_Submission_Weighted_Global_TernaryFiniteLedger
import Definitions.hex_ca.hex_a7.Def_Submission_Weighted_Global_TernaryPrincipalDimensions
import Theorems.hex_ad.hex_96.Thm_ThreeSum_WeightedGlobalPrincipalDimensions_output_log_pos
import Theorems.hex_25.hex_3b.Thm_ThreeSum_Parameters_log_two_pos
import Theorems.hex_93.hex_68.Thm_ThreeSum_WeightedGlobalParameters_log_two_pos


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalPrincipalDimensions
open Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalDimensionBounds
open WeightedGlobalCoverScale WeightedGlobalLocalParameters WeightedGlobalFiniteLedger
namespace ThreeSum.WeightedGlobalPrincipalDimensions
theorem _root_.solution {m : ℕ} (hm : 0 < m) :
    1+2*incidenceSlope m/Real.log (outputSize m : ℝ)=incidenceCharge m := by
  unfold incidenceCharge incidenceSlope outputRate primeRate
  have hL : (fixedLength m : ℝ) ≠ 0 := by unfold fixedLength; exact_mod_cast (Nat.mul_pos (by decide : 0 < 30000000000000) hm).ne'
  field_simp [output_log_pos hm |>.ne',hL,log_two_pos.ne'] <;> ring
end ThreeSum.WeightedGlobalPrincipalDimensions
