-- Prove2me | solution 1 for ThreeSum.SharedReportingBankSources.source_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:20:12.063769+00:00
-- url     : https://prove2.me/submissions/20153673-6f94-4d40-ae8e-abdea124ff7c

import Definitions.hex_d0.hex_3b.Def_Submission_ThreeSum_SharedReportingBankSources
import Definitions.hex_4d.hex_01.Def_Submission_ThreeSum_SourceBandFinite
import Definitions.hex_28.hex_92.Def_Submission_ThreeSum_SharedReportingBankSourceBounds
import Theorems.hex_5a.hex_40.Thm_ThreeSum_BandPartition_length_le
import Theorems.hex_11.hex_6e.Thm_ThreeSum_BandWeightedScore_length_le
import Theorems.hex_e7.hex_aa.Thm_ThreeSum_SourceBandPartition_source_card


set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankSources
open Light SubsetAddress BlockIndexedQuery GlobalEncoding
namespace ThreeSum.SharedReportingBankSources
theorem _root_.solution (n g i : ℕ) : (SourceBandPartition.source n g i).card ≤ g := by
  rw [SourceBandPartition.source_card]
  exact BandPartition.length_le n g i
end ThreeSum.SharedReportingBankSources
