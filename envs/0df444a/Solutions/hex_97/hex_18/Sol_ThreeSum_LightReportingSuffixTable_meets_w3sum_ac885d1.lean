-- Prove2me | solution 1 for ThreeSum.LightReportingSuffixTable.meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:35:09.333705+00:00
-- url     : https://prove2.me/submissions/09cdf71f-7f96-4524-84a4-3114aaf32db8

import Definitions.hex_20.hex_38.Def_Submission_ThreeSum_LightReportingSuffixBatch
import Definitions.hex_aa.hex_4f.Def_Submission_ThreeSum_LightReportingSuffixTable
import Theorems.hex_7f.hex_c0.Thm_Light_Meets_mono_time
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_bb.hex_fa.Thm_Light_SameOn_refl
import Theorems.hex_91.hex_c9.Thm_Light_SameOutside2_refl
import Theorems.hex_79.hex_26.Thm_Light_SameOutside_refl
import Theorems.hex_b9.hex_99.Thm_Light_frame_append_zeros
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_60.hex_62.Thm_ThreeSum_BlockEncoding_leftSubset_fromSubsets
import Theorems.hex_76.hex_b9.Thm_ThreeSum_BlockEncoding_rightSubset_fromSubsets
import Theorems.hex_63.hex_12.Thm_ThreeSum_BlockEncoding_row_leftSubset
import Theorems.hex_86.hex_7b.Thm_ThreeSum_BlockEncoding_row_outputSubset
import Theorems.hex_d8.hex_f6.Thm_ThreeSum_BlockEncoding_row_rightSubset
import Theorems.hex_63.hex_22.Thm_ThreeSum_BlockIndex_coordEquiv_val
import Theorems.hex_19.hex_c3.Thm_ThreeSum_BlockIndex_indexSet_card
import Theorems.hex_de.hex_2a.Thm_ThreeSum_BlockIndex_indexSet_subset
import Theorems.hex_92.hex_9d.Thm_ThreeSum_BlockIndex_indexSet_union
import Theorems.hex_2e.hex_df.Thm_ThreeSum_BlockIndex_index_unindex
import Theorems.hex_3c.hex_66.Thm_ThreeSum_BlockIndex_mem_indexSet
import Theorems.hex_bf.hex_5f.Thm_ThreeSum_BlockIndex_unindex_index
import Theorems.hex_f0.hex_bc.Thm_ThreeSum_BlockIndexedQuery_prefixIndices_card
import Theorems.hex_a6.hex_14.Thm_ThreeSum_BlockRows_flat_row
import Theorems.hex_0e.hex_ff.Thm_ThreeSum_BlockRows_mem_flat
import Theorems.hex_31.hex_17.Thm_ThreeSum_BlockRows_mem_join
import Theorems.hex_f2.hex_7f.Thm_ThreeSum_BlockRows_mem_prefixIndices
import Theorems.hex_cd.hex_ac.Thm_ThreeSum_BlockRows_mem_row
import Theorems.hex_66.hex_a2.Thm_ThreeSum_BlockRows_row_flat
import Theorems.hex_dd.hex_00.Thm_ThreeSum_BlockRows_row_inter
import Theorems.hex_b8.hex_60.Thm_ThreeSum_BlockRows_row_join
import Theorems.hex_8f.hex_b4.Thm_ThreeSum_BlockRows_row_sdiff
import Theorems.hex_13.hex_af.Thm_ThreeSum_BlockRows_row_union
import Theorems.hex_ad.hex_80.Thm_ThreeSum_BoxStages_mem_prefix
import Theorems.hex_b8.hex_6f.Thm_ThreeSum_BoxStages_prefix_all
import Theorems.hex_a1.hex_05.Thm_ThreeSum_BoxStages_prefix_zero
import Theorems.hex_4c.hex_3a.Thm_ThreeSum_BoxStages_stageValue_all
import Theorems.hex_7f.hex_36.Thm_ThreeSum_BoxStages_stageValue_zero
import Theorems.hex_6e.hex_f3.Thm_ThreeSum_ExplicitLayers_leaves_length
import Theorems.hex_44.hex_5d.Thm_ThreeSum_ExplicitLayers_missing_length
import Theorems.hex_35.hex_bc.Thm_ThreeSum_ExplicitLayers_valueSum_zero
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_79.hex_e0.Thm_ThreeSum_LightBlockQuery_meets
import Definitions.hex_85.hex_7b.Def_WeightedCache3SUM_Alias_180c3abfd6d390ad
import Definitions.hex_78.hex_36.Def_WeightedCache3SUM_Alias_395153661a990775
import Definitions.hex_65.hex_ff.Def_WeightedCache3SUM_Alias_443601c744eb157d
import Theorems.hex_78.hex_19.Thm_ThreeSum_LightBoxSum_partialSum_length
import Theorems.hex_0f.hex_f4.Thm_ThreeSum_LightBoxSum_time_bound
import Definitions.hex_69.hex_b5.Def_WeightedCache3SUM_Alias_84a6d1c69132a490
import Theorems.hex_e2.hex_1e.Thm_ThreeSum_LightCanonicalBoxSum_time_bound
import Definitions.hex_58.hex_2c.Def_WeightedCache3SUM_Alias_673095557addf664
import Theorems.hex_2a.hex_16.Thm_ThreeSum_LightDownsetAddress_time_bound
import Definitions.hex_2f.hex_7a.Def_WeightedCache3SUM_Alias_31257a44f822c74e
import Theorems.hex_4a.hex_19.Thm_ThreeSum_LightDownsetSize_time_bound
import Theorems.hex_b6.hex_4f.Thm_ThreeSum_LightExplicitSum_meets
import Theorems.hex_3b.hex_72.Thm_ThreeSum_LightExplicitSum_time_bound
import Theorems.hex_cf.hex_73.Thm_ThreeSum_LightLeafSum_meets
import Theorems.hex_02.hex_4d.Thm_ThreeSum_LightLeafSum_partialSum_length
import Theorems.hex_3e.hex_03.Thm_ThreeSum_LightLeafSum_time_bound
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_d3.hex_ef.Def_WeightedCache3SUM_Alias_2ab790e73b946b9f
import Theorems.hex_2d.hex_d5.Thm_ThreeSum_LightMaskMinimum_time_bound
import Definitions.hex_f8.hex_16.Def_WeightedCache3SUM_Alias_c287aeb916bf4368
import Theorems.hex_d0.hex_31.Thm_ThreeSum_LightMaskUnion_time_bound
import Definitions.hex_8f.hex_82.Def_WeightedCache3SUM_Alias_e3ff37f6db941441
import Theorems.hex_d8.hex_aa.Thm_ThreeSum_LightQueryBox_time_bound
import Definitions.hex_94.hex_c8.Def_WeightedCache3SUM_Alias_daea56ef26e5693b
import Theorems.hex_ee.hex_c0.Thm_ThreeSum_LightQueryEnumeration_time_bound
import Definitions.hex_b4.hex_e1.Def_WeightedCache3SUM_Alias_874c626a95c648fa
import Theorems.hex_23.hex_6d.Thm_ThreeSum_LightQueryWeights_time_bound
import Definitions.hex_1d.hex_a5.Def_WeightedCache3SUM_Alias_7aba91d69ad782cd
import Theorems.hex_3a.hex_d5.Thm_ThreeSum_LightReportingSuffixBatch_time_bound
import Definitions.hex_cf.hex_ee.Def_WeightedCache3SUM_Alias_4b224c9ee30c137c
import Theorems.hex_9c.hex_68.Thm_ThreeSum_LightReportingSuffixCell_time_bound
import Definitions.hex_57.hex_74.Def_WeightedCache3SUM_Alias_3cbba57b9f47c556
import Theorems.hex_40.hex_b3.Thm_ThreeSum_LightSignedBoxSetup_meets
import Theorems.hex_0d.hex_d8.Thm_ThreeSum_LightSignedBoxSetup_time_bound
import Theorems.hex_a9.hex_1e.Thm_ThreeSum_LightSignedLeafBatch_meets
import Theorems.hex_0d.hex_06.Thm_ThreeSum_LightSignedLeafBatch_storedThrough_of_on
import Theorems.hex_4c.hex_d6.Thm_ThreeSum_LightSignedLeafBatch_time_bound
import Theorems.hex_06.hex_2d.Thm_ThreeSum_LightSignedLeafBatch_values_layer
import Theorems.hex_18.hex_8e.Thm_ThreeSum_LightSignedLeafCell_meets
import Theorems.hex_54.hex_a4.Thm_ThreeSum_LightSignedLeafCell_time_bound
import Definitions.hex_4f.hex_b1.Def_WeightedCache3SUM_Alias_d9b8d9638683d951
import Theorems.hex_6b.hex_a6.Thm_ThreeSum_LightSignedLeafGeneral_time_bound
import Theorems.hex_6c.hex_e2.Thm_ThreeSum_LightSignedLeafTable_meets
import Theorems.hex_58.hex_e9.Thm_ThreeSum_LightSignedLeafTable_time_bound
import Theorems.hex_34.hex_b0.Thm_ThreeSum_LightSignedLeaf_meets
import Theorems.hex_9a.hex_51.Thm_ThreeSum_LightSignedLeaf_time_bound
import Theorems.hex_34.hex_a6.Thm_ThreeSum_LightSparseQuery_meets
import Theorems.hex_bd.hex_b4.Thm_ThreeSum_LightSparseQuery_time_bound
import Definitions.hex_97.hex_d7.Def_WeightedCache3SUM_Alias_5c1e55e66cf081b7
import Theorems.hex_64.hex_5b.Thm_ThreeSum_LightStageLookup_time_bound
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Definitions.hex_30.hex_5c.Def_WeightedCache3SUM_Alias_037fdff845f4735d
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Definitions.hex_d5.hex_84.Def_WeightedCache3SUM_Alias_faf0bf412734022a
import Theorems.hex_ca.hex_bd.Thm_ThreeSum_LightWeightedEnumeration_output_length
import Theorems.hex_94.hex_6d.Thm_ThreeSum_LightWeightedEnumeration_output_zero
import Theorems.hex_d1.hex_dd.Thm_ThreeSum_LightWeightedEnumeration_total_succ
import Theorems.hex_79.hex_35.Thm_ThreeSum_LightWeightedEnumeration_total_zero
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Theorems.hex_7e.hex_b4.Thm_ThreeSum_LightZetaBatch_time_bound
import Theorems.hex_4f.hex_8b.Thm_ThreeSum_LightZetaBatch_values_layer
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Theorems.hex_7a.hex_d1.Thm_ThreeSum_LightZetaCell_time_bound
import Theorems.hex_9b.hex_f6.Thm_ThreeSum_LightZetaPass_choose_le_cap
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Definitions.hex_9d.hex_6e.Def_WeightedCache3SUM_Alias_223d9caf4e7f660b
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5
import Definitions.hex_2f.hex_5f.Def_WeightedCache3SUM_Alias_c2a1891cab57c5b2
import Theorems.hex_2c.hex_10.Thm_ThreeSum_MaskDifference_subsetMask_empty
import Theorems.hex_32.hex_b6.Thm_ThreeSum_MaskUnion_scanSet_all
import Theorems.hex_25.hex_a6.Thm_ThreeSum_MaskUnion_scanSet_zero
import Theorems.hex_1a.hex_09.Thm_ThreeSum_OneHotMask_extend_fin
import Theorems.hex_56.hex_8b.Thm_ThreeSum_OneHotMask_mem_natPositions
import Theorems.hex_aa.hex_e4.Thm_ThreeSum_QueryCoordinates_mem_positions
import Theorems.hex_70.hex_14.Thm_ThreeSum_QueryCoordinates_missingSets_length
import Theorems.hex_83.hex_eb.Thm_ThreeSum_QueryCoordinates_positions_length
import Theorems.hex_0c.hex_1a.Thm_ThreeSum_QueryCoordinates_positions_toFinset
import Theorems.hex_ad.hex_f9.Thm_ThreeSum_QueryCoordinates_positions_zero
import Theorems.hex_99.hex_5d.Thm_ThreeSum_QueryCoordinates_selectedPowers_length
import Theorems.hex_61.hex_97.Thm_ThreeSum_QueryCoordinates_selectedPowers_sum
import Theorems.hex_0e.hex_42.Thm_ThreeSum_QueryCoordinates_selectedPowers_zero
import Theorems.hex_f9.hex_88.Thm_ThreeSum_QueryCoordinates_setLayer_length
import Theorems.hex_a9.hex_64.Thm_ThreeSum_QueryCoordinates_total_weights
import Theorems.hex_7a.hex_27.Thm_ThreeSum_ReportingHostSuffix_liftSet_card
import Theorems.hex_8f.hex_93.Thm_ThreeSum_ReportingHostSuffix_liftSet_empty
import Theorems.hex_68.hex_3e.Thm_ThreeSum_ReportingHostSuffix_mem_lowerSet
import Theorems.hex_fa.hex_6c.Thm_ThreeSum_ReportingHostSuffix_shiftEmbedding_val
import Theorems.hex_da.hex_56.Thm_ThreeSum_SignedLeaf_mem_explicitMissing
import Theorems.hex_d1.hex_99.Thm_ThreeSum_SubsetAddress_enumerateLayer_length
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_f3.hex_63.Thm_ThreeSum_SubsetAddress_mem_enumerateLayer
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_d9.hex_06.Thm_ThreeSum_SubsetAddress_subsetRank_lt
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_b1.hex_fb.Thm_ThreeSum_SubsetStages_mem_suffix
import Theorems.hex_48.hex_d0.Thm_ThreeSum_SubsetStages_stageValue_all
import Theorems.hex_a5.hex_f5.Thm_ThreeSum_SubsetStages_stageValue_zero
import Theorems.hex_39.hex_0d.Thm_ThreeSum_SubsetStages_suffix_all
import Theorems.hex_2d.hex_8d.Thm_ThreeSum_SubsetStages_suffix_zero
import Theorems.hex_ca.hex_57.Thm_ThreeSum_SubsetTransport_reindex_map
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.BlockEncoding.leftSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.rightSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.row_leftSubset
attribute [local simp] ThreeSum.BlockEncoding.row_outputSubset
attribute [local simp] ThreeSum.BlockEncoding.row_rightSubset
attribute [local simp] ThreeSum.BlockIndex.coordEquiv_val
attribute [local simp] ThreeSum.BlockIndex.indexSet_card
attribute [local simp] ThreeSum.BlockIndex.indexSet_subset
attribute [local simp] ThreeSum.BlockIndex.indexSet_union
attribute [local simp] ThreeSum.BlockIndex.index_unindex
attribute [local simp] ThreeSum.BlockIndex.mem_indexSet
attribute [local simp] ThreeSum.BlockIndex.unindex_index
attribute [local simp] ThreeSum.BlockIndexedQuery.prefixIndices_card
attribute [local simp] ThreeSum.BlockRows.flat_row
attribute [local simp] ThreeSum.BlockRows.mem_flat
attribute [local simp] ThreeSum.BlockRows.mem_join
attribute [local simp] ThreeSum.BlockRows.mem_prefixIndices
attribute [local simp] ThreeSum.BlockRows.mem_row
attribute [local simp] ThreeSum.BlockRows.row_flat
attribute [local simp] ThreeSum.BlockRows.row_inter
attribute [local simp] ThreeSum.BlockRows.row_join
attribute [local simp] ThreeSum.BlockRows.row_sdiff
attribute [local simp] ThreeSum.BlockRows.row_union
attribute [local simp] ThreeSum.BoxStages.mem_prefix
attribute [local simp] ThreeSum.BoxStages.prefix_all
attribute [local simp] ThreeSum.BoxStages.prefix_zero
attribute [local simp] ThreeSum.BoxStages.stageValue_all
attribute [local simp] ThreeSum.BoxStages.stageValue_zero
attribute [local simp] ThreeSum.ExplicitLayers.leaves_length
attribute [local simp] ThreeSum.ExplicitLayers.missing_length
attribute [local simp] ThreeSum.ExplicitLayers.valueSum_zero
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightBoxSum.partialSum_length
attribute [local simp] ThreeSum.LightLeafSum.partialSum_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero
attribute [local simp] ThreeSum.LightWeightedEnumeration.output_length
attribute [local simp] ThreeSum.LightWeightedEnumeration.output_zero
attribute [local simp] ThreeSum.LightWeightedEnumeration.total_succ
attribute [local simp] ThreeSum.LightWeightedEnumeration.total_zero
attribute [local simp] ThreeSum.MaskDifference.subsetMask_empty
attribute [local simp] ThreeSum.MaskUnion.scanSet_all
attribute [local simp] ThreeSum.MaskUnion.scanSet_zero
attribute [local simp] ThreeSum.OneHotMask.extend_fin
attribute [local simp] ThreeSum.OneHotMask.mem_natPositions
attribute [local simp] ThreeSum.QueryCoordinates.mem_positions
attribute [local simp] ThreeSum.QueryCoordinates.missingSets_length
attribute [local simp] ThreeSum.QueryCoordinates.positions_length
attribute [local simp] ThreeSum.QueryCoordinates.positions_toFinset
attribute [local simp] ThreeSum.QueryCoordinates.positions_zero
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_length
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_sum
attribute [local simp] ThreeSum.QueryCoordinates.selectedPowers_zero
attribute [local simp] ThreeSum.QueryCoordinates.setLayer_length
attribute [local simp] ThreeSum.QueryCoordinates.total_weights
attribute [local simp] ThreeSum.ReportingHostSuffix.liftSet_card
attribute [local simp] ThreeSum.ReportingHostSuffix.liftSet_empty
attribute [local simp] ThreeSum.ReportingHostSuffix.mem_lowerSet
attribute [local simp] ThreeSum.ReportingHostSuffix.shiftEmbedding_val
attribute [local simp] ThreeSum.SignedLeaf.mem_explicitMissing
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.SubsetStages.mem_suffix
attribute [local simp] ThreeSum.SubsetStages.stageValue_all
attribute [local simp] ThreeSum.SubsetStages.stageValue_zero
attribute [local simp] ThreeSum.SubsetStages.suffix_all
attribute [local simp] ThreeSum.SubsetStages.suffix_zero
attribute [local simp] ThreeSum.SubsetTransport.reindex_map
set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingSuffixTable
open Light ThreeSum.SubsetAddress ThreeSum.LightZetaCell
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress ReportingHostSuffix
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightReportingSuffixTable
theorem _root_.solution {pMain pEnumSetup pEnum pBatch pCell pLeaf pAddress : ℕ}
    (hmain : P[pMain]? = some (body pEnumSetup pBatch)) (C : LightSignedLeafCell.Procs P pLeaf pAddress)
    (hEnumSetup : P[pEnumSetup]? = some (LightSubsetEnumerationSetup.body C.pPowers pEnum))
    (hEnum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hBatch : P[pBatch]? = some (LightReportingSuffixBatch.body pCell))
    (hCell : P[pCell]? = some (LightReportingSuffixCell.body pLeaf pAddress)) {μ : ℕ → ℤ}
    {W V offset sourceCut boxCut stage baseL baseR dst maskBase work B D d : ℕ} (hfit : offset + V ≤ W)
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ) (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W)
    (hboxCut : boxCut ≤ V) (hstage : stage ≤ W) (hdataL : baseL + (W + 1) * downsetCap W sourceCut ≤ maskBase)
    (hdataR : baseR + (W + 1) * downsetCap W sourceCut ≤ maskBase) (hdst : dst + downsetCap V boxCut ≤ maskBase)
    (hmasks : maskBase + downsetCap V boxCut ≤ work)
    (hsepL : Apart baseL ((W + 1) * downsetCap W sourceCut) dst (downsetCap V boxCut))
    (hsepR : Apart baseR ((W + 1) * downsetCap W sourceCut) dst (downsetCap V boxCut))
    (hspace : work + 1 + tableSize W + (W + 1) ≤ lim.space) (hword : (((W + 1) * 2 ^ (W + 1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2 ^ stage * B) * (2 ^ stage * D) : ℕ) : ℤ) ≤ lim.word) (hpreL : preL.card + boxCut ≤ sourceCut)
    (hpreR : preR.card + boxCut ≤ sourceCut) (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D) (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W) (hd : d + W + 9 ≤ lim.depth) :
    Meets lim P pMain d
      [W, sourceCut, boxCut, stage, preL.card, subsetMask preL, preR.card, subsetMask preR, V, 2 ^ offset, baseL, baseR,
        dst, maskBase, work]
      μ (time W V boxCut)
      (fun _ μ' =>
        TableAt μ' dst boxCut (leafWeight hfit f g stage preL preR) ∧
          KeptBut μ μ' maskBase dst (downsetCap V boxCut)) :=
  by
  have hV : V ≤ W := by omega
  have hword₀ : ((2 ^ (V + 1) : ℕ) : ℤ) ≤ lim.word :=
    by
    have hh : (2 ^ (V + 1) : ℕ) ≤ (W + 1) * 2 ^ (W + 1) :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (by exact_mod_cast hh : ((2 ^ (V + 1) : ℕ) : ℤ) ≤ (((W + 1) * 2 ^ (W + 1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine
    Ends.for (Inv hfit μ sourceCut boxCut stage baseL baseR dst maskBase work preL preR f g) (boxCut + 1)
      (roundBudget W V boxCut) ?start ?round ?done ?bound (hT := by
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega)))
  case start =>
    refine ⟨0, 0, μ, ?_, SameOn.refl, ?_⟩
    · simp [update_frame_setLocal]
      change
        frame
            [(W : ℤ), sourceCut, boxCut, stage, preL.card, subsetMask preL, preR.card, subsetMask preR, V, 2 ^ offset,
              baseL, baseR, dst, maskBase, work, 0] =
          frame
            ([(W : ℤ), sourceCut, boxCut, stage, preL.card, subsetMask preL, preR.card, subsetMask preR, V, 2 ^ offset,
                baseL, baseR, dst, maskBase, work, 0] ++
              [0, 0])
      exact (frame_append_zeros _ 2).symm
    · intro S hS
      simp [LightSignedLeafTable.stageValues]
  case round =>
    rintro j _ hj _ ⟨n, r, μ', rfl, hkept, hout⟩
    have hjcut : j ≤ boxCut := by omega
    have hchoose := LightZetaPass.choose_le_cap hboxCut hjcut
    have hsourceL : LightZetaStages.StoredThrough μ' baseL sourceCut f W :=
      LightSignedLeafBatch.storedThrough_of_on hstoredL
        (by
          intro i hi₀ hi₁
          exact hkept i ⟨by omega, by omega⟩)
    have hsourceR : LightZetaStages.StoredThrough μ' baseR sourceCut g W :=
      LightSignedLeafBatch.storedThrough_of_on hstoredR
        (by
          intro i hi₀ hi₁
          exact hkept i ⟨by omega, by omega⟩)
    have hen :=
      LightSubsetEnumerationSetup.meets (d := d + 1) hEnumSetup C.setup.powers hEnum (μ := μ') (L := V) (k := j) (dst :=
        maskBase) (work := work) hw (by omega) hword₀ (by omega) (by omega) (by omega)
    have hentime : LightSubsetEnumerationSetup.time V j ≤ enumBudget V boxCut :=
      (LightSubsetEnumerationSetup.time_bound V j).trans
        (Nat.mul_le_mul_left (800 * (V + 1)) (Nat.succ_le_succ hchoose))
    unfold roundBody roundBudget
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      first
      | refine _root_.Light.Ends.callToThen ((hen.mono_time hentime) _ (by omega)) ?_ ?_ ?_ ?_
      | refine _root_.Light.Ends.callToThen (hen.mono_time hentime) ?_ ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, enumBudget,
              batchBudget]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [enumBudget, batchBudget] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 => omega
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, enumBudget, batchBudget] <;> omega)
      on_goal -1 =>
        (rintro count μ₁ ⟨hcount, hseg, hpowers, henkept⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
    have hsourceL₁ : LightZetaStages.StoredThrough μ₁ baseL sourceCut f W :=
      LightSignedLeafBatch.storedThrough_of_on hsourceL
        (by
          intro i hi₀ hi₁
          exact henkept i ⟨by omega, Or.inl (by omega)⟩)
    have hsourceR₁ : LightZetaStages.StoredThrough μ₁ baseR sourceCut g W :=
      LightSignedLeafBatch.storedThrough_of_on hsourceR
        (by
          intro i hi₀ hi₁
          exact henkept i ⟨by omega, Or.inl (by omega)⟩)
    have hb :=
      LightReportingSuffixBatch.meets (d := d + 1) hBatch hCell C hfit (enumerateLayer V j) preL preR f g hw hcut hstage
        (by omega) (by omega) (by omega) (by rw [enumerateLayer_length]; omega) hsepL hsepR (Or.inr hdst) hspace hword
        hproductWord hpreL hpreR hf hg hsourceL₁ hsourceR₁ hseg (fun m hm => (mem_enumerateLayer V j m).mp hm) hjcut
        (by omega)
    have hbtime : LightReportingSuffixBatch.time W V (enumerateLayer V j).length ≤ batchBudget W V boxCut :=
      by
      rw [enumerateLayer_length]
      exact
        (LightReportingSuffixBatch.time_bound hV (V.choose j)).trans
          (Nat.mul_le_mul_left (9400 * (W + 1) ^ 2) (Nat.succ_le_succ hchoose))
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      first
      | refine _root_.Light.Ends.callToThen ((hb.mono_time hbtime) _ (by omega)) ?_ ?_ ?_ ?_
      | refine _root_.Light.Ends.callToThen (hb.mono_time hbtime) ?_ ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hcount,
              enumerateLayer_length, enumBudget, batchBudget]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hcount, enumerateLayer_length, enumBudget, batchBudget] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 => omega
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hcount, enumerateLayer_length, enumBudget,
              batchBudget] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hnew, hbkept⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
    refine ⟨by simp, count, res, μ₂, ?_, ?_, ?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      exact (hbkept i ⟨by omega, hi.2⟩).trans ((henkept i ⟨by omega, Or.inl hi.1⟩).trans (hkept i hi))
    · intro T hT
      have hr := subsetRank_lt hT
      have hn := hnew T hT
      rw [LightSignedLeafBatch.values_layer] at hn
      have hbefore : μ₁ (dst + subsetRank T) = μ' (dst + subsetRank T) := henkept _ ⟨by omega, Or.inl (by omega)⟩
      by_cases heq : T.card = j
      · have hlt : T.card < j + 1 := by omega
        simpa only [LightSignedLeafTable.stageValues, heq, ite_true, show j < j + 1 by omega] using hn
      · rw [if_neg heq, hbefore, hout T hT] at hn
        have hlt : T.card < j + 1 ↔ T.card < j := by omega
        simpa only [LightSignedLeafTable.stageValues, hlt] using hn
  case done =>
    rintro _ _ ⟨n, r, μ', rfl, hkept, hout⟩
    refine ⟨?_, hkept⟩
    intro T hT
    simpa only [LightSignedLeafTable.stageValues, show T.card < boxCut + 1 by omega, ite_true] using hout T hT
  case bound =>
    rintro j _ hj _ ⟨n, r, μ', rfl, _, _⟩
    ( (try have := _root_.Light.Std.space_le (by assumption))
      (try have := _root_.Light.Std.const_le (by assumption))
      simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
end ThreeSum.LightReportingSuffixTable
