-- Prove2me | solution 1 for ThreeSum.LightEncodedColorFiniteSources.program_meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T18:08:21.070013+00:00
-- url     : https://prove2.me/submissions/bc6bf955-e079-43c7-b76f-9f84e0c5a03a

import Definitions.hex_58.hex_91.Def_Submission_ThreeSum_EncodedColorSourcesCosts
import Definitions.hex_d6.hex_30.Def_Submission_ThreeSum_SourceFiniteRetention
import Definitions.hex_63.hex_51.Def_Submission_ThreeSum_LightEncodedColorFiniteSources
import Theorems.hex_d4.hex_c7.Thm_ThreeSum_LightEncodedColorFiniteSources_free_le_base
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_07.hex_9b.Thm_Light_MatAt_keep
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_11.hex_cf.Thm_Light_Need_Ok_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_0a.hex_8f.Thm_Light_SegN_keep
import Theorems.hex_db.hex_8e.Thm_Light_Seg_keep
import Theorems.hex_37.hex_d6.Thm_Light_SolvedIn_mono
import Theorems.hex_e2.hex_a4.Thm_Light_VecAt_keep
import Theorems.hex_2c.hex_72.Thm_ThreeSum_BandScales_bandSize_pos
import Theorems.hex_55.hex_92.Thm_ThreeSum_BlockSourceSharing_width_eq
import Theorems.hex_79.hex_cc.Thm_ThreeSum_ColorBandBounds_space_le
import Theorems.hex_1d.hex_15.Thm_ThreeSum_ColorBandBounds_time_le
import Theorems.hex_9e.hex_31.Thm_ThreeSum_ColorBandBounds_word_le
import Theorems.hex_34.hex_c7.Thm_ThreeSum_EncodedColorSourcesCosts_time_le
import Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
import Definitions.hex_3f.hex_49.Def_WeightedCache3SUM_Alias_f4d14ad9782635c8
import Theorems.hex_37.hex_5b.Thm_ThreeSum_LightBandCandidates_program_meets
import Theorems.hex_8c.hex_bf.Thm_ThreeSum_LightBandEnumeration_At_keep
import Theorems.hex_f4.hex_62.Thm_ThreeSum_LightBandEnumeration_program_meets
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_f6.hex_bf.Thm_ThreeSum_LightBandPartition_program_meets
import Definitions.hex_8c.hex_00.Def_WeightedCache3SUM_Alias_a6ca635f54b46105
import Theorems.hex_e7.hex_70.Thm_ThreeSum_LightBandPreprocessing_program_meets
import Theorems.hex_87.hex_1c.Thm_ThreeSum_LightBandRawACatalog_program_meets
import Theorems.hex_05.hex_ad.Thm_ThreeSum_LightBandRawAColor_program_meets
import Theorems.hex_30.hex_05.Thm_ThreeSum_LightBandRawA_program_meets
import Theorems.hex_4f.hex_10.Thm_ThreeSum_LightBlockBoxes_program_meets
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_d8.hex_d3.Thm_ThreeSum_LightBlockQuery_program_meets
import Theorems.hex_e0.hex_74.Thm_ThreeSum_LightBlockSourceHashes_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_e5.hex_c9.Thm_ThreeSum_LightBoxStages_program_meets
import Theorems.hex_40.hex_c0.Thm_ThreeSum_LightBoxSum_program_meets
import Theorems.hex_5f.hex_2c.Thm_ThreeSum_LightCanonicalBoxSum_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_f4.hex_98.Thm_ThreeSum_LightClassFilter_program_meets
import Theorems.hex_09.hex_ec.Thm_ThreeSum_LightColorArray_program_meets
import Theorems.hex_44.hex_84.Thm_ThreeSum_LightColorBands_program_meets
import Theorems.hex_94.hex_eb.Thm_ThreeSum_LightColorClasses_program_meets
import Theorems.hex_47.hex_ce.Thm_ThreeSum_LightColorIndex_program_meets
import Theorems.hex_b5.hex_ea.Thm_ThreeSum_LightCoverGreedy_program_meets
import Theorems.hex_16.hex_c5.Thm_ThreeSum_LightCoverKeyData_program_meets
import Theorems.hex_3c.hex_de.Thm_ThreeSum_LightCoverScores_program_meets
import Theorems.hex_1d.hex_9a.Thm_ThreeSum_LightCoverSelect_program_meets
import Theorems.hex_7b.hex_25.Thm_ThreeSum_LightCoverUpdate_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_99.hex_fa.Thm_ThreeSum_LightDownsetAddress_program_meets
import Theorems.hex_7e.hex_0e.Thm_ThreeSum_LightDownsetEnumerationSetup_program_meets
import Theorems.hex_28.hex_79.Thm_ThreeSum_LightDownsetEnumeration_program_meets
import Theorems.hex_4c.hex_ca.Thm_ThreeSum_LightDownsetSize_program_meets
import Definitions.hex_81.hex_72.Def_WeightedCache3SUM_Alias_f4dfed36bb9fd46e
import Theorems.hex_cf.hex_30.Thm_ThreeSum_LightExplicitSum_program_meets
import Definitions.hex_c8.hex_a4.Def_WeightedCache3SUM_Alias_645c59421f5229aa
import Theorems.hex_ee.hex_ed.Thm_ThreeSum_LightHeaderBands_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_e4.hex_28.Thm_ThreeSum_LightKaratsuba_time_le
import Theorems.hex_2b.hex_31.Thm_ThreeSum_LightLeafSum_program_meets
import Theorems.hex_8d.hex_87.Thm_ThreeSum_LightLocalCounts_program_meets
import Theorems.hex_a7.hex_58.Thm_ThreeSum_LightLocalCoverSchedule_program_meets
import Theorems.hex_43.hex_d8.Thm_ThreeSum_LightLocalParameters_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_de.hex_b7.Thm_ThreeSum_LightMaskMinimum_program_meets
import Theorems.hex_43.hex_2a.Thm_ThreeSum_LightMaskUnion_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_66.hex_60.Thm_ThreeSum_LightNatPower_program_meets
import Theorems.hex_1b.hex_1e.Thm_ThreeSum_LightNormalize_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_6b.hex_e2.Thm_ThreeSum_LightOriginalOffset_program_meets
import Theorems.hex_17.hex_9e.Thm_ThreeSum_LightOutputDecodeDigits_program_meets
import Theorems.hex_03.hex_ca.Thm_ThreeSum_LightOutputDecodeDivide_program_meets
import Theorems.hex_e6.hex_aa.Thm_ThreeSum_LightPairFlags_program_meets
import Theorems.hex_bc.hex_78.Thm_ThreeSum_LightPrimality_program_meets
import Theorems.hex_aa.hex_aa.Thm_ThreeSum_LightPrimeChain_program_meets
import Theorems.hex_62.hex_fa.Thm_ThreeSum_LightPrimeMinimum_program_meets
import Theorems.hex_d9.hex_17.Thm_ThreeSum_LightPrimePool_program_meets
import Theorems.hex_fa.hex_3e.Thm_ThreeSum_LightQueryBox_program_meets
import Theorems.hex_93.hex_9d.Thm_ThreeSum_LightQueryEnumeration_program_meets
import Theorems.hex_dd.hex_16.Thm_ThreeSum_LightQueryWeights_program_meets
import Theorems.hex_ef.hex_da.Thm_ThreeSum_LightRadixDigit_program_meets
import Theorems.hex_65.hex_a9.Thm_ThreeSum_LightRadixKeys_program_meets
import Theorems.hex_b7.hex_c5.Thm_ThreeSum_LightRadixRows_program_meets
import Theorems.hex_86.hex_2b.Thm_ThreeSum_LightRawAKeys_program_meets
import Theorems.hex_79.hex_39.Thm_ThreeSum_LightReportingAffine_program_meets
import Definitions.hex_29.hex_38.Def_WeightedCache3SUM_Alias_c19df7a51d8d0351
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_de.hex_9e.Thm_ThreeSum_LightSelectedPrime_program_meets
import Theorems.hex_82.hex_8f.Thm_ThreeSum_LightSign_program_meets
import Theorems.hex_ef.hex_6a.Thm_ThreeSum_LightSignedBoxSetup_program_meets
import Theorems.hex_38.hex_99.Thm_ThreeSum_LightSignedLeafGeneral_program_meets
import Theorems.hex_de.hex_e3.Thm_ThreeSum_LightSignedLeafTable_program_meets
import Theorems.hex_26.hex_bf.Thm_ThreeSum_LightSignedLeaf_program_meets
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets
import Theorems.hex_e5.hex_14.Thm_ThreeSum_LightSortedBands_Prepared_keep
import Theorems.hex_f9.hex_b7.Thm_ThreeSum_LightSortedBands_program_meets
import Theorems.hex_42.hex_89.Thm_ThreeSum_LightSourceBuild_program_meets
import Theorems.hex_d5.hex_f1.Thm_ThreeSum_LightSourceGather_program_meets
import Theorems.hex_07.hex_18.Thm_ThreeSum_LightSourceHistogram_program_meets
import Theorems.hex_a5.hex_8b.Thm_ThreeSum_LightSourceOccurrenceArray_program_meets
import Theorems.hex_d1.hex_31.Thm_ThreeSum_LightSourceResidues_program_meets
import Theorems.hex_12.hex_1e.Thm_ThreeSum_LightSparseQuery_program_meets
import Theorems.hex_08.hex_c4.Thm_ThreeSum_LightStageLookup_program_meets
import Theorems.hex_e6.hex_79.Thm_ThreeSum_LightSubsetEnumerationSetup_program_meets
import Theorems.hex_7d.hex_72.Thm_ThreeSum_LightSubsetEnumeration_program_meets
import Theorems.hex_da.hex_b9.Thm_ThreeSum_LightSubsetSetup_program_meets
import Theorems.hex_1b.hex_9c.Thm_ThreeSum_LightWantedJoin_program_meets
import Definitions.hex_e3.hex_c7.Def_WeightedCache3SUM_Alias_631140e497667d8d
import Theorems.hex_72.hex_49.Thm_ThreeSum_LightWeightDecode_program_meets
import Theorems.hex_73.hex_07.Thm_ThreeSum_LightWeightRow_program_meets
import Theorems.hex_b2.hex_27.Thm_ThreeSum_LightWeightedEnumeration_program_meets
import Theorems.hex_33.hex_3b.Thm_ThreeSum_LightWeightedScore_program_meets
import Theorems.hex_bf.hex_60.Thm_ThreeSum_LightZetaCell_program_meets
import Theorems.hex_0f.hex_9f.Thm_ThreeSum_LightZetaPass_program_meets
import Theorems.hex_9c.hex_d3.Thm_ThreeSum_LightZetaStages_program_meets
import Theorems.hex_0d.hex_aa.Thm_ThreeSum_SourceFiniteCosts_space_le
import Theorems.hex_59.hex_ee.Thm_ThreeSum_SourceFiniteCosts_time_le
import Theorems.hex_f3.hex_a2.Thm_ThreeSum_SourceFiniteCosts_word_le
import Definitions.hex_31.hex_fa.Def_WeightedCache3SUM_Alias_a24aa8421bb15a36


set_option autoImplicit false
open ThreeSum ThreeSum.LightEncodedColorFiniteSources
open Light Scales TrimScales BandScales
variable {lim : Limits} {d : ℕ}
namespace ThreeSum.LightEncodedColorFiniteSources
theorem _root_.solution {μ : ℕ → ℤ} {free av ae bv be cv ce tables rec vals n p U M : ℕ} [NeZero M]
    {originalA originalB originalC A B C xs : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} {rA : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+256*mu n+17 ≤ lim.depth) (hn : 0 < n) (hp : 0 < p)
    (hA : originalA.length ≤ n) (hB : originalB.length ≤ n) (hC : originalC.length ≤ n)
    (hav : av+n ≤ free) (hae : ae+2+2*n ≤ free)
    (hbv : bv+n ≤ free) (hbe : be+2+2*n ≤ free)
    (hcv : cv+n ≤ free) (hce : ce+2+2*n ≤ free)
    (htables : tables+ColorBandBounds.count n (bandSize n) ≤ free)
    (hrecords : rec+4*ColorBandBounds.count n (bandSize n) ≤ free)
    (hcatalog : LightBandRawA.space vals (ColorBandBounds.count n (bandSize n)) (bandSize n) ≤ free)
    (hspace : SourceFiniteCosts.space (base free n p M xs) n p U M ≤ lim.space)
    (hword : (SourceFiniteCosts.word n p U M : ℤ) ≤ lim.word)
    (hboundB : ∀ z ∈ originalB, |z| ≤ (U : ℤ)) (hboundC : ∀ z ∈ originalC, |z| ≤ (U : ℤ))
    (H : SourceFiniteData.Normalized μ av ae bv be cv ce tables rec vals (bandSize n) (bandSize_pos n)
      originalA originalB originalC A B C hsA hsB hsC rA)
    (hcover : LightCoverKeyData.Stored μ free (microHalf (inputBits n)) (blockCount (inputBits n)))
    (hwanted : LightWantedSetup.Output μ
      (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length) M
      (LightGuardedWanted.left p xs) (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
      (3*xs.length) (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
      (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n)))) :
    Meets lim LightEncodedColorSources.program 80 d (args free bv be cv ce n p xs.length) μ
      (EncodedColorSourcesCosts.time n p U M)
      (fun r ν =>
        SourceFiniteData.Normalized ν av ae bv be cv ce tables rec vals (bandSize n) (bandSize_pos n)
          originalA originalB originalC A B C hsA hsB hsC rA ∧
        SourceFiniteData.Stored ν (base free n p M xs) (bandSize n) p
          (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) B C
          (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n)) : ℤ) r ∧
        LightCoverKeyData.Stored ν free (microHalf (inputBits n)) (blockCount (inputBits n)) ∧
        LightWantedSetup.Output ν
          (LightGuardedWanted.wantedFree free (microHalf (inputBits n)) (blockCount (inputBits n)) xs.length) M
          (LightGuardedWanted.left p xs) (LightGuardedWanted.right (microHalf (inputBits n)) (blockCount (inputBits n)))
          (3*xs.length) (LightGuardedWanted.totalKeys (microHalf (inputBits n)) (blockCount (inputBits n)))
          (RawAKeyLists.selected M p xs (microHalf (inputBits n)) (blockCount (inputBits n))) ∧
        Kept μ ν (base free n p M xs)) := by
  have repB := H.2.2.1
  have repC := H.2.2.2.1
  have hnB : B.length ≤ n := repB.2.1.trans hB
  have hnC : C.length ≤ n := repC.2.1.trans hC
  have hbase := free_le_base free n p M xs
  have hdepth : d+blockCount (inputBits n)*(512*microHalf (inputBits n))+17 ≤ lim.depth := by
    rwa [BlockSourceSharing.width_eq]
  have hcut : mu n ≤ blockCount (inputBits n)*(512*microHalf (inputBits n)) := by
    rw [BlockSourceSharing.width_eq]
    omega
  have hs := (SourceFiniteCosts.space_le (base := base free n p M xs) (p := p) (U := U) (D := M)
    hn hnB hnC).trans hspace
  have hw' : (LightSourceControlsHost.word B.length C.length (bandSize n) p
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) U M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (SourceFiniteCosts.word_le hnB hnC)).trans hword
  have run := LightEncodedColorSources.program_meets (μ := μ) (free := free)
    (p := p) (h := microHalf (inputBits n)) (J := blockCount (inputBits n)) (cut := mu n) (U := U) (M := M)
    (xs := xs) hw hdepth hp hcut (by omega) (by omega) (by omega) (by omega) hs hw'
    repB repC hboundB hboundC hcover hwanted
  apply run.mono (EncodedColorSourcesCosts.time_le hn hnB hnC)
  intro r ν ⟨sources,cover,wanted,kept⟩
  exact ⟨H.keep kept hA hB hC (hav.trans hbase) (hae.trans hbase) (hbv.trans hbase) (hbe.trans hbase)
    (hcv.trans hbase) (hce.trans hbase) (htables.trans hbase) (hrecords.trans hbase) (hcatalog.trans hbase),
    sources,cover,wanted,kept⟩
end ThreeSum.LightEncodedColorFiniteSources
