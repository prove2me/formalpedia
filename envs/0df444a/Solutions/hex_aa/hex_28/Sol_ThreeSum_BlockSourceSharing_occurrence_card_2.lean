-- Prove2me | solution 2 for ThreeSum.BlockSourceSharing.occurrence_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:57.644587+00:00
-- url     : https://prove2.me/submissions/af7b5129-637f-4996-96d2-1e880740c95f

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Definitions.hex_e3.hex_c4.Def_Submission_ThreeSum_LightSourceGather
import Definitions.hex_32.hex_b9.Def_Submission_ThreeSum_ReportingHostSuffixCosts
import Definitions.hex_e7.hex_85.Def_Submission_ThreeSum_StageBounds
import Definitions.hex_d3.hex_be.Def_Submission_ThreeSum_BlockSourceSharing
set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceSharing
open BlockEncoding GlobalEncoding BlockIndexedQuery SubsetAddress
open Scales TrimScales CostLedger StageBounds
theorem solution (h J : ℕ) : Fintype.card (Occurrences h J) = scheduleSize h^J := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
