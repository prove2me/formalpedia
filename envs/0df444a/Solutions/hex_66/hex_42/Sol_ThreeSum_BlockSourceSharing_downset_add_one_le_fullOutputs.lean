-- Prove2me | solution 1 for ThreeSum.BlockSourceSharing.downset_add_one_le_fullOutputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:52:27.54925+00:00
-- url     : https://prove2.me/submissions/3a476a2c-7367-416c-89ad-3da9ac887445

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Definitions.hex_e3.hex_c4.Def_Submission_ThreeSum_LightSourceGather
import Definitions.hex_32.hex_b9.Def_Submission_ThreeSum_ReportingHostSuffixCosts
import Definitions.hex_e7.hex_85.Def_Submission_ThreeSum_StageBounds
import Definitions.hex_d3.hex_be.Def_Submission_ThreeSum_BlockSourceSharing
import Theorems.hex_4d.hex_f7.Thm_ThreeSum_ReportingHostSuffixCosts_downsetCap_add_one_le_layer


set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceSharing
open BlockEncoding GlobalEncoding BlockIndexedQuery SubsetAddress
open Scales TrimScales CostLedger StageBounds
namespace ThreeSum.BlockSourceSharing
theorem _root_.solution (n : ℕ) :
    downsetCap (256*mu n) (mu n)+1 ≤ (256*mu n+2)*fullOutputs n :=
  ReportingHostSuffixCosts.downsetCap_add_one_le_layer (by omega)
end ThreeSum.BlockSourceSharing
