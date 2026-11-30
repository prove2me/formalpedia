-- Prove2me | solution 1 for ThreeSum.BlockSourceSharing.gatherWork_le_encoderCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:36:47.064145+00:00
-- url     : https://prove2.me/submissions/9df671d9-f39e-4f3e-b4a9-c25a20b23386

import Definitions.hex_51.hex_61.Def_Submission_ThreeSum_BlockIndexedQuery
import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Definitions.hex_e3.hex_c4.Def_Submission_ThreeSum_LightSourceGather
import Definitions.hex_32.hex_b9.Def_Submission_ThreeSum_ReportingHostSuffixCosts
import Definitions.hex_e7.hex_85.Def_Submission_ThreeSum_StageBounds
import Definitions.hex_d3.hex_be.Def_Submission_ThreeSum_BlockSourceSharing
import Theorems.hex_66.hex_42.Thm_ThreeSum_BlockSourceSharing_downset_add_one_le_fullOutputs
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
import Theorems.hex_9c.hex_68.Thm_ThreeSum_LightReportingSuffixCell_time_bound
import Theorems.hex_ce.hex_1a.Thm_ThreeSum_LightReportingSuffixSetup_time_bound
import Definitions.hex_b5.hex_0c.Def_WeightedCache3SUM_Alias_306830be6786141e
import Theorems.hex_0d.hex_d8.Thm_ThreeSum_LightSignedBoxSetup_time_bound
import Theorems.hex_4c.hex_d6.Thm_ThreeSum_LightSignedLeafBatch_time_bound
import Theorems.hex_54.hex_a4.Thm_ThreeSum_LightSignedLeafCell_time_bound
import Theorems.hex_6b.hex_a6.Thm_ThreeSum_LightSignedLeafGeneral_time_bound
import Theorems.hex_58.hex_e9.Thm_ThreeSum_LightSignedLeafTable_time_bound
import Theorems.hex_9a.hex_51.Thm_ThreeSum_LightSignedLeaf_time_bound
import Theorems.hex_da.hex_e8.Thm_ThreeSum_LightSourceGather_time_bound
import Theorems.hex_62.hex_1f.Thm_ThreeSum_LightSourceHistogram_time_bound
import Theorems.hex_d7.hex_65.Thm_ThreeSum_LightSourceResidues_time_bound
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
open ThreeSum ThreeSum.BlockSourceSharing
open BlockEncoding GlobalEncoding BlockIndexedQuery SubsetAddress
open Scales TrimScales CostLedger StageBounds
namespace ThreeSum.BlockSourceSharing
theorem _root_.solution (n E : ℕ) :
    gatherWork n E ≤ 326*(256*mu n+1)*(Nat.log 2 (E+1)+1)*encoderCount n := by
  have ht := LightSourceGather.time_bound (downsetCap (256*mu n) (mu n)) E
  have hd := downset_add_one_le_fullOutputs n
  have hh : LightSourceGather.time (downsetCap (256*mu n) (mu n)) E ≤
      326*(256*mu n+1)*(Nat.log 2 (E+1)+1)*fullOutputs n := by
    calc
      _ ≤ 163*(downsetCap (256*mu n) (mu n)+1)*(Nat.log 2 (E+1)+1) := by nlinarith
      _ ≤ 163*((256*mu n+2)*fullOutputs n)*(Nat.log 2 (E+1)+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 163 hd)
      _ ≤ 163*((2*(256*mu n+1))*fullOutputs n)*(Nat.log 2 (E+1)+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 163 (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by ring
  calc
    _ ≤ 2*bandCount n*scheduleCount n*(326*(256*mu n+1)*(Nat.log 2 (E+1)+1)*fullOutputs n) :=
      Nat.mul_le_mul_left _ hh
    _ = _ := by unfold encoderCount; ring
end ThreeSum.BlockSourceSharing
