-- Prove2me | solution 1 for ThreeSum.SharedReportingBankResourceBounds.polynomial_part_powerBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:52:22.71642+00:00
-- url     : https://prove2.me/submissions/c67cfdde-5a73-4540-95b7-a8795c0f0533

import Definitions.hex_39.hex_b0.Def_Submission_ThreeSum_SharedReportingBankResourceBoundsScales
import Definitions.hex_a2.hex_95.Def_Submission_ThreeSum_SharedReportingBankResourceBoundsPolynomial
import Theorems.hex_a1.hex_97.Thm_ThreeSum_SharedReportingBankResourceBounds_magnitude_powerBound
import Theorems.hex_e1.hex_2c.Thm_ThreeSum_ArithmeticStageBounds_identity_powerBound
import Definitions.hex_84.hex_53.Def_WeightedCache3SUM_Alias_851b6603dbe122fe
import Theorems.hex_1a.hex_5f.Thm_ThreeSum_StageBounds_PowerBound_const
import Theorems.hex_96.hex_a5.Thm_ThreeSum_StageBounds_PowerBound_mono_exponent
import Theorems.hex_04.hex_00.Thm_ThreeSum_StageBounds_PowerBound_mul
import Theorems.hex_f4.hex_94.Thm_ThreeSum_StageBounds_PowerBound_pow


set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankResourceBounds
open Scales StageBounds Filter Light
open scoped Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace ThreeSum.SharedReportingBankResourceBounds
theorem _root_.solution : PowerBound polynomialPart 10242 := by
  have hm := magnitude_powerBound.add_same
    ((PowerBound.const 1).mono_exponent (by norm_num : (0 : ℝ) ≤ 2048))
  have hn := ArithmeticStageBounds.identity_powerBound.add_same
    ((PowerBound.const 1).mono_exponent (by norm_num : (0 : ℝ) ≤ 1))
  have hh := ((PowerBound.const 5000).mul (hm.pow 5)).mul (hn.pow 2)
  convert hh using 1 <;> (first | rfl | norm_num [polynomialPart])
end ThreeSum.SharedReportingBankResourceBounds
