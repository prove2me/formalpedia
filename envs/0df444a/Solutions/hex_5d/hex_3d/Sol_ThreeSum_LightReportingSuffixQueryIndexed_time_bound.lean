-- Prove2me | solution 1 for ThreeSum.LightReportingSuffixQueryIndexed.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:38:43.488144+00:00
-- url     : https://prove2.me/submissions/8fe2f343-6049-4c25-b339-ff31b2ed7af5

import Definitions.hex_57.hex_2f.Def_Submission_ThreeSum_LightReportingSuffixQueryHost
import Definitions.hex_14.hex_4d.Def_Submission_ThreeSum_LightReportingSuffixBoxes
import Definitions.hex_66.hex_7c.Def_Submission_ThreeSum_LightReportingSuffixQueryIndexed
import Theorems.hex_17.hex_6a.Thm_ThreeSum_BlockIndexedQuery_suffixStage_le
import Definitions.hex_78.hex_36.Def_WeightedCache3SUM_Alias_395153661a990775
import Theorems.hex_0f.hex_f4.Thm_ThreeSum_LightBoxSum_time_bound
import Theorems.hex_e2.hex_1e.Thm_ThreeSum_LightCanonicalBoxSum_time_bound
import Theorems.hex_2a.hex_16.Thm_ThreeSum_LightDownsetAddress_time_bound
import Theorems.hex_4a.hex_19.Thm_ThreeSum_LightDownsetSize_time_bound
import Theorems.hex_3b.hex_72.Thm_ThreeSum_LightExplicitSum_time_bound
import Theorems.hex_3e.hex_03.Thm_ThreeSum_LightLeafSum_time_bound
import Theorems.hex_2d.hex_d5.Thm_ThreeSum_LightMaskMinimum_time_bound
import Theorems.hex_d0.hex_31.Thm_ThreeSum_LightMaskUnion_time_bound
import Theorems.hex_d8.hex_aa.Thm_ThreeSum_LightQueryBox_time_bound
import Theorems.hex_ee.hex_c0.Thm_ThreeSum_LightQueryEnumeration_time_bound
import Theorems.hex_23.hex_6d.Thm_ThreeSum_LightQueryWeights_time_bound
import Theorems.hex_3a.hex_d5.Thm_ThreeSum_LightReportingSuffixBatch_time_bound
import Theorems.hex_76.hex_a0.Thm_ThreeSum_LightReportingSuffixBoxes_residual_le_suffix
import Theorems.hex_9c.hex_68.Thm_ThreeSum_LightReportingSuffixCell_time_bound
import Theorems.hex_16.hex_dc.Thm_ThreeSum_LightReportingSuffixExplicit_time_bound
import Theorems.hex_f2.hex_a7.Thm_ThreeSum_LightReportingSuffixLower_time_bound
import Theorems.hex_e7.hex_ed.Thm_ThreeSum_LightReportingSuffixQueryHost_time_bound
import Definitions.hex_85.hex_b5.Def_WeightedCache3SUM_Alias_d5b1b0bdde74f397
import Theorems.hex_ce.hex_1a.Thm_ThreeSum_LightReportingSuffixSetup_time_bound
import Theorems.hex_d5.hex_a4.Thm_ThreeSum_LightReportingSuffixSum_time_bound
import Definitions.hex_b5.hex_0c.Def_WeightedCache3SUM_Alias_306830be6786141e
import Theorems.hex_0d.hex_d8.Thm_ThreeSum_LightSignedBoxSetup_time_bound
import Theorems.hex_4c.hex_d6.Thm_ThreeSum_LightSignedLeafBatch_time_bound
import Theorems.hex_54.hex_a4.Thm_ThreeSum_LightSignedLeafCell_time_bound
import Theorems.hex_6b.hex_a6.Thm_ThreeSum_LightSignedLeafGeneral_time_bound
import Theorems.hex_58.hex_e9.Thm_ThreeSum_LightSignedLeafTable_time_bound
import Theorems.hex_9a.hex_51.Thm_ThreeSum_LightSignedLeaf_time_bound
import Theorems.hex_bd.hex_b4.Thm_ThreeSum_LightSparseQuery_time_bound
import Theorems.hex_64.hex_5b.Thm_ThreeSum_LightStageLookup_time_bound
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Theorems.hex_7e.hex_b4.Thm_ThreeSum_LightZetaBatch_time_bound
import Theorems.hex_7a.hex_d1.Thm_ThreeSum_LightZetaCell_time_bound
import Definitions.hex_9d.hex_6e.Def_WeightedCache3SUM_Alias_223d9caf4e7f660b
import Definitions.hex_2f.hex_5f.Def_WeightedCache3SUM_Alias_c2a1891cab57c5b2


set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingSuffixQueryIndexed
open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix
variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace ThreeSum.LightReportingSuffixQueryIndexed
theorem _root_.solution {h J k t : ℕ} (ht : t ≤ residualSize h J k+1) :
    LightReportingSuffixQueryHost.time (width h J) (suffixStage J (512*h) k) (residualSize h J k) t ≤
      18000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J k) t+1) :=
  LightReportingSuffixQueryHost.time_bound (suffixStage_le J (512*h) k)
    LightReportingSuffixBoxes.residual_le_suffix ht
end ThreeSum.LightReportingSuffixQueryIndexed
