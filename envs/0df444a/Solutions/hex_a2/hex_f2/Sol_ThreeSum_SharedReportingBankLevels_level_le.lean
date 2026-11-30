-- Prove2me | solution 1 for ThreeSum.SharedReportingBankLevels.level_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:21:08.449444+00:00
-- url     : https://prove2.me/submissions/9a93c6c1-a4ee-492a-8438-957a6c054e9d

import Definitions.hex_37.hex_eb.Def_Submission_ThreeSum_SharedReportingBankMemory
import Definitions.hex_27.hex_a2.Def_Submission_ThreeSum_LightSwitchDepth
import Definitions.hex_4e.hex_5d.Def_Submission_ThreeSum_SharedReportingBankLevels

set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankLevels
open Light SubsetAddress LightReportingPrefixCatalog LightReportingSuffixCatalog
open SharedReportingBankLayout SharedReportingBankData
set_option maxHeartbeats 1400000
namespace ThreeSum.SharedReportingBankLevels
theorem _root_.solution {J k : ℕ} (hk : k ≤ LightSwitchDepth.depth J) : k ≤ J := by
  have hh := Nat.div_mul_le_self (13*J) 20
  unfold LightSwitchDepth.depth at hk
  omega
end ThreeSum.SharedReportingBankLevels
