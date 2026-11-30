-- Prove2me | solution 1 for ThreeSum.SharedReportingBankResourceBounds.levels_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:18:49.663887+00:00
-- url     : https://prove2.me/submissions/42c8170c-2230-44f9-ae6f-0de384477b0e

import Definitions.hex_40.hex_31.Def_Submission_ThreeSum_SharedReportingBankCosts
import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_e3.hex_f3.Def_Submission_ThreeSum_SharedReportingBankResourceBounds
import Theorems.hex_a2.hex_f2.Thm_ThreeSum_SharedReportingBankLevels_level_le


set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankResourceBounds
open Light SubsetAddress SharedReportingBankLayout SharedReportingBankLevels
open SharedReportingBankHeader SharedReportingBankRows
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
namespace ThreeSum.SharedReportingBankResourceBounds
theorem _root_.solution (J : ℕ) : levels J ≤ J+1 := by
  have hh := level_le (show LightSwitchDepth.depth J ≤ LightSwitchDepth.depth J from le_rfl)
  unfold levels
  omega
end ThreeSum.SharedReportingBankResourceBounds
