-- Prove2me | solution 1 for ThreeSum.SharedReportingBankLevels.span_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:49:12.633353+00:00
-- url     : https://prove2.me/submissions/f6b655c7-7714-4d78-91ee-74f391049046

import Definitions.hex_37.hex_eb.Def_Submission_ThreeSum_SharedReportingBankMemory
import Definitions.hex_27.hex_a2.Def_Submission_ThreeSum_LightSwitchDepth
import Definitions.hex_4e.hex_5d.Def_Submission_ThreeSum_SharedReportingBankLevels
import Theorems.hex_96.hex_1b.Thm_ThreeSum_SharedReportingBankLevels_span_succ

set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankLevels
open Light SubsetAddress LightReportingPrefixCatalog LightReportingSuffixCatalog
open SharedReportingBankLayout SharedReportingBankData
set_option maxHeartbeats 1400000
namespace ThreeSum.SharedReportingBankLevels
theorem _root_.solution (h : ℕ) : Monotone (prefixSpan h) :=
  monotone_nat_of_le_succ (fun k => by rw [span_succ]; omega)
end ThreeSum.SharedReportingBankLevels
