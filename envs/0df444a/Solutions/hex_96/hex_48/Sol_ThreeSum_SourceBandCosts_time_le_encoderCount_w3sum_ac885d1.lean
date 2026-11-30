-- Prove2me | solution 1 for ThreeSum.SourceBandCosts.time_le_encoderCount_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:14:52.497741+00:00
-- url     : https://prove2.me/submissions/798bfb89-1b16-435d-ac61-dfb3fa760745

import Definitions.hex_1b.hex_fb.Def_Submission_ThreeSum_LightSourceBandSetup
import Definitions.hex_de.hex_f4.Def_Submission_ThreeSum_BlockSourceCatalogCosts
import Mathlib.Data.Nat.Choose.Vandermonde
import Definitions.hex_b4.hex_85.Def_Submission_ThreeSum_SourceBandCosts
import Theorems.hex_5d.hex_eb.Thm_ThreeSum_SourceBandCosts_input_le_encoderCount
import Theorems.hex_31.hex_c9.Thm_ThreeSum_SourceBandCosts_bands_modulus_le_encoderCount
import Theorems.hex_e2.hex_fa.Thm_ThreeSum_SourceBandCosts_bands_le_encoderCount
import Theorems.hex_41.hex_52.Thm_ThreeSum_SourceBandCosts_size_le_bandCount
import Theorems.hex_2c.hex_72.Thm_ThreeSum_BandScales_bandSize_pos
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Definitions.hex_09.hex_a6.Def_WeightedCache3SUM_Alias_62675b0b68a02f51
import Definitions.hex_25.hex_62.Def_WeightedCache3SUM_Alias_8e086529b85f69a3
import Theorems.hex_33.hex_8a.Thm_ThreeSum_LightBlockSourceHashes_time_bound
import Theorems.hex_fb.hex_8c.Thm_ThreeSum_LightBlockSourceRetainedProgram_time_bound
import Definitions.hex_78.hex_36.Def_WeightedCache3SUM_Alias_395153661a990775
import Theorems.hex_0f.hex_f4.Thm_ThreeSum_LightBoxSum_time_bound
import Theorems.hex_e2.hex_1e.Thm_ThreeSum_LightCanonicalBoxSum_time_bound
import Theorems.hex_2a.hex_16.Thm_ThreeSum_LightDownsetAddress_time_bound
import Definitions.hex_38.hex_3d.Def_WeightedCache3SUM_Alias_432686f9c1a6224e
import Definitions.hex_82.hex_10.Def_WeightedCache3SUM_Alias_f1b1ba0c94539568
import Theorems.hex_4a.hex_19.Thm_ThreeSum_LightDownsetSize_time_bound
import Theorems.hex_3b.hex_72.Thm_ThreeSum_LightExplicitSum_time_bound
import Theorems.hex_3e.hex_03.Thm_ThreeSum_LightLeafSum_time_bound
import Theorems.hex_dc.hex_c7.Thm_ThreeSum_LightLocalCoverRow_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Theorems.hex_2d.hex_d5.Thm_ThreeSum_LightMaskMinimum_time_bound
import Theorems.hex_d0.hex_31.Thm_ThreeSum_LightMaskUnion_time_bound
import Theorems.hex_de.hex_9c.Thm_ThreeSum_LightPairFlags_time_bound
import Theorems.hex_d8.hex_aa.Thm_ThreeSum_LightQueryBox_time_bound
import Theorems.hex_ee.hex_c0.Thm_ThreeSum_LightQueryEnumeration_time_bound
import Theorems.hex_23.hex_6d.Thm_ThreeSum_LightQueryWeights_time_bound
import Theorems.hex_3a.hex_d5.Thm_ThreeSum_LightReportingSuffixBatch_time_bound
import Theorems.hex_9c.hex_68.Thm_ThreeSum_LightReportingSuffixCell_time_bound
import Theorems.hex_ce.hex_1a.Thm_ThreeSum_LightReportingSuffixSetup_time_bound
import Definitions.hex_b5.hex_0c.Def_WeightedCache3SUM_Alias_306830be6786141e
import Theorems.hex_15.hex_52.Thm_ThreeSum_LightResidueHistogram_time_bound
import Theorems.hex_0d.hex_d8.Thm_ThreeSum_LightSignedBoxSetup_time_bound
import Theorems.hex_4c.hex_d6.Thm_ThreeSum_LightSignedLeafBatch_time_bound
import Theorems.hex_54.hex_a4.Thm_ThreeSum_LightSignedLeafCell_time_bound
import Theorems.hex_6b.hex_a6.Thm_ThreeSum_LightSignedLeafGeneral_time_bound
import Theorems.hex_58.hex_e9.Thm_ThreeSum_LightSignedLeafTable_time_bound
import Theorems.hex_9a.hex_51.Thm_ThreeSum_LightSignedLeaf_time_bound
import Theorems.hex_80.hex_d3.Thm_ThreeSum_LightSmallDivide_time_bound
import Theorems.hex_cb.hex_ba.Thm_ThreeSum_LightSourceBandBatch_time_bound
import Theorems.hex_4b.hex_62.Thm_ThreeSum_LightSourceBandSetup_time_bound
import Theorems.hex_e5.hex_38.Thm_ThreeSum_LightSourceBucketFromHistogram_time_bound
import Theorems.hex_fb.hex_96.Thm_ThreeSum_LightSourceBucketOriginal_time_bound
import Theorems.hex_cd.hex_31.Thm_ThreeSum_LightSourceBuild_time_bound
import Theorems.hex_22.hex_4d.Thm_ThreeSum_LightSourceFlagArray_time_bound
import Theorems.hex_da.hex_e8.Thm_ThreeSum_LightSourceGather_time_bound
import Theorems.hex_62.hex_1f.Thm_ThreeSum_LightSourceHistogram_time_bound
import Theorems.hex_a4.hex_c5.Thm_ThreeSum_LightSourceMaskFlags_time_bound
import Definitions.hex_c5.hex_cc.Def_WeightedCache3SUM_Alias_5747fe39e5f06311
import Theorems.hex_e5.hex_00.Thm_ThreeSum_LightSourcePreparation_time_bound
import Theorems.hex_d7.hex_65.Thm_ThreeSum_LightSourceResidues_time_bound
import Theorems.hex_24.hex_e2.Thm_ThreeSum_LightSourceRetainedStages_time_bound
import Theorems.hex_6b.hex_5a.Thm_ThreeSum_LightSourceRowFlag_time_bound
import Theorems.hex_49.hex_a4.Thm_ThreeSum_LightSourceStages_time_bound
import Theorems.hex_0e.hex_aa.Thm_ThreeSum_LightSourceTrim_time_bound
import Theorems.hex_bd.hex_b4.Thm_ThreeSum_LightSparseQuery_time_bound
import Theorems.hex_64.hex_5b.Thm_ThreeSum_LightStageLookup_time_bound
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Theorems.hex_9e.hex_4a.Thm_ThreeSum_LightWeightDecode_time_bound
import Theorems.hex_7e.hex_b4.Thm_ThreeSum_LightZetaBatch_time_bound
import Theorems.hex_7a.hex_d1.Thm_ThreeSum_LightZetaCell_time_bound
import Definitions.hex_9d.hex_6e.Def_WeightedCache3SUM_Alias_223d9caf4e7f660b
import Definitions.hex_2f.hex_5f.Def_WeightedCache3SUM_Alias_c2a1891cab57c5b2


set_option autoImplicit false
open ThreeSum ThreeSum.SourceBandCosts
open Scales TrimScales StageBounds CostLedger BandScales LocalCoverBounds
namespace ThreeSum.SourceBandCosts
theorem _root_.solution {N n p U D : ℕ} (hN : N ≤ n) :
    LightSourceBandSetup.time N (bandSize n) p
      (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) U D ≤
      (1016*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+1946)*encoderCount n+560 := by
  have ht := LightSourceBandSetup.time_bound N (bandSize n) p
    (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) U D (bandSize_pos n)
  have hn := hN.trans (input_le_encoderCount n)
  have hb := size_le_bandCount hN
  have hm := (Nat.mul_le_mul_right
    (BlockSourceEncoding.modulus (microHalf (inputBits n)) (blockCount (inputBits n))) hb).trans
      (bands_modulus_le_encoderCount n)
  have hbc := hb.trans (bands_le_encoderCount n)
  have hscan := Nat.mul_le_mul_left 1016 (Nat.mul_le_mul_right
    (Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1) hn)
  nlinarith
end ThreeSum.SourceBandCosts
