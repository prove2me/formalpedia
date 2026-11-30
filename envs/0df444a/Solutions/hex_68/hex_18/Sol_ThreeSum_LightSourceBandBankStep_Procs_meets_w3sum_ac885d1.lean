-- Prove2me | solution 1 for ThreeSum.LightSourceBandBankStep.Procs.meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:50:46.205092+00:00
-- url     : https://prove2.me/submissions/96adede9-b23c-484d-ae7a-6754457a037f

import Definitions.hex_58.hex_67.Def_Submission_ThreeSum_LightSourceBandHistSelect
import Definitions.hex_05.hex_31.Def_Submission_ThreeSum_SourceBandBankLayout
import Definitions.hex_1c.hex_ca.Def_Submission_ThreeSum_LightSourceBandBankStep
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_d2.hex_77.Thm_ThreeSum_BandPartition_size_le
import Theorems.hex_14.hex_8d.Thm_ThreeSum_BlockCoefficientRows_mapRow_fin
import Theorems.hex_82.hex_48.Thm_ThreeSum_BlockCoefficientRows_occurrenceIndices_fin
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
import Theorems.hex_00.hex_3d.Thm_ThreeSum_BlockSourceCatalogCosts_work_address
import Definitions.hex_c0.hex_70.Def_WeightedCache3SUM_Alias_00da40658bb1c003
import Theorems.hex_42.hex_64.Thm_ThreeSum_BlockSourceEncoding_modulus_cast
import Theorems.hex_68.hex_47.Thm_ThreeSum_BlockSourceEncoding_modulus_pos
import Theorems.hex_36.hex_9c.Thm_ThreeSum_BlockSourceFlags_candidateIndices_fin
import Theorems.hex_d1.hex_4e.Thm_ThreeSum_BlockSourceOccurrenceOrder_outputOccurrences_representative
import Theorems.hex_ad.hex_80.Thm_ThreeSum_BoxStages_mem_prefix
import Theorems.hex_b8.hex_6f.Thm_ThreeSum_BoxStages_prefix_all
import Theorems.hex_a1.hex_05.Thm_ThreeSum_BoxStages_prefix_zero
import Theorems.hex_4c.hex_3a.Thm_ThreeSum_BoxStages_stageValue_all
import Theorems.hex_7f.hex_36.Thm_ThreeSum_BoxStages_stageValue_zero
import Theorems.hex_b6.hex_2e.Thm_ThreeSum_CyclicFold_asPolynomial_replicate_zero
import Theorems.hex_6e.hex_f3.Thm_ThreeSum_ExplicitLayers_leaves_length
import Theorems.hex_44.hex_5d.Thm_ThreeSum_ExplicitLayers_missing_length
import Theorems.hex_35.hex_bc.Thm_ThreeSum_ExplicitLayers_valueSum_zero
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_4d.hex_f7.Thm_ThreeSum_Karatsuba_asPolynomial_coeff
import Theorems.hex_6e.hex_a8.Thm_ThreeSum_Karatsuba_asPolynomial_minus
import Theorems.hex_6f.hex_17.Thm_ThreeSum_Karatsuba_asPolynomial_negate
import Theorems.hex_01.hex_44.Thm_ThreeSum_Karatsuba_asPolynomial_plus
import Theorems.hex_23.hex_78.Thm_ThreeSum_Karatsuba_asPolynomial_shift
import Theorems.hex_40.hex_fc.Thm_ThreeSum_Karatsuba_length_minus
import Theorems.hex_d7.hex_80.Thm_ThreeSum_Karatsuba_length_negate
import Theorems.hex_ef.hex_4f.Thm_ThreeSum_Karatsuba_length_plus
import Theorems.hex_ec.hex_24.Thm_ThreeSum_Karatsuba_length_shift
import Theorems.hex_bc.hex_9d.Thm_ThreeSum_Karatsuba_minus_getD
import Theorems.hex_ee.hex_36.Thm_ThreeSum_Karatsuba_plus_getD
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Theorems.hex_79.hex_e0.Thm_ThreeSum_LightBlockQuery_meets
import Theorems.hex_6d.hex_c1.Thm_ThreeSum_LightBlockSourceBatchLayout_banks_le_work
import Theorems.hex_46.hex_9a.Thm_ThreeSum_LightBlockSourceBatchLayout_masks_le_work
import Theorems.hex_37.hex_1b.Thm_ThreeSum_LightBlockSourceBatchLayout_right_end
import Definitions.hex_f3.hex_f2.Def_WeightedCache3SUM_Alias_0d1a8110a0635644
import Definitions.hex_56.hex_6c.Def_WeightedCache3SUM_Alias_e53bbf83b76e0442
import Theorems.hex_67.hex_c3.Thm_ThreeSum_LightBlockSourceCatalog_Procs_meets
import Definitions.hex_f4.hex_d3.Def_WeightedCache3SUM_Alias_244efc85702348f3
import Definitions.hex_c5.hex_ff.Def_WeightedCache3SUM_Alias_5f0dc31657648884
import Definitions.hex_f9.hex_05.Def_WeightedCache3SUM_Alias_a7dfb79b11046052
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_85.hex_7b.Def_WeightedCache3SUM_Alias_180c3abfd6d390ad
import Definitions.hex_65.hex_ff.Def_WeightedCache3SUM_Alias_443601c744eb157d
import Theorems.hex_78.hex_19.Thm_ThreeSum_LightBoxSum_partialSum_length
import Definitions.hex_69.hex_b5.Def_WeightedCache3SUM_Alias_84a6d1c69132a490
import Definitions.hex_6e.hex_dc.Def_WeightedCache3SUM_Alias_f318d8b49c9fc733
import Definitions.hex_1c.hex_42.Def_WeightedCache3SUM_Alias_2b9c97c844160a97
import Theorems.hex_55.hex_aa.Thm_ThreeSum_LightCoverSelect_Procs_meets
import Theorems.hex_d4.hex_70.Thm_ThreeSum_LightCoverSelect_meets
import Definitions.hex_db.hex_3a.Def_WeightedCache3SUM_Alias_7c6295bca57f98dc
import Definitions.hex_58.hex_2c.Def_WeightedCache3SUM_Alias_673095557addf664
import Definitions.hex_72.hex_97.Def_WeightedCache3SUM_Alias_f8e3ce9eb3f48862
import Definitions.hex_4f.hex_52.Def_WeightedCache3SUM_Alias_2ae6d2b4167e20c4
import Definitions.hex_2f.hex_7a.Def_WeightedCache3SUM_Alias_31257a44f822c74e
import Theorems.hex_b6.hex_4f.Thm_ThreeSum_LightExplicitSum_meets
import Theorems.hex_2b.hex_67.Thm_ThreeSum_LightHashHistogram_Procs_meets
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_cf.hex_73.Thm_ThreeSum_LightLeafSum_meets
import Theorems.hex_02.hex_4d.Thm_ThreeSum_LightLeafSum_partialSum_length
import Definitions.hex_dd.hex_db.Def_WeightedCache3SUM_Alias_d5eaa25d4585cc6b
import Definitions.hex_6a.hex_e1.Def_WeightedCache3SUM_Alias_da105011ac4dcdd4
import Definitions.hex_6e.hex_84.Def_WeightedCache3SUM_Alias_04fc0611b78e7896
import Definitions.hex_ba.hex_6c.Def_WeightedCache3SUM_Alias_a64b3be7ea8b7b19
import Definitions.hex_1b.hex_52.Def_WeightedCache3SUM_Alias_82db098e10427a83
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_d3.hex_ef.Def_WeightedCache3SUM_Alias_2ab790e73b946b9f
import Definitions.hex_f8.hex_16.Def_WeightedCache3SUM_Alias_c287aeb916bf4368
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_2c.hex_eb.Def_WeightedCache3SUM_Alias_54f2bf19dfb01d66
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_6b.hex_e5.Def_WeightedCache3SUM_Alias_9176929b72776235
import Definitions.hex_8f.hex_82.Def_WeightedCache3SUM_Alias_e3ff37f6db941441
import Definitions.hex_94.hex_c8.Def_WeightedCache3SUM_Alias_daea56ef26e5693b
import Definitions.hex_b4.hex_e1.Def_WeightedCache3SUM_Alias_874c626a95c648fa
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Definitions.hex_1d.hex_a5.Def_WeightedCache3SUM_Alias_7aba91d69ad782cd
import Definitions.hex_cf.hex_ee.Def_WeightedCache3SUM_Alias_4b224c9ee30c137c
import Definitions.hex_cc.hex_8b.Def_WeightedCache3SUM_Alias_dc0a334da481a327
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Definitions.hex_57.hex_74.Def_WeightedCache3SUM_Alias_3cbba57b9f47c556
import Theorems.hex_40.hex_b3.Thm_ThreeSum_LightSignedBoxSetup_meets
import Theorems.hex_a9.hex_1e.Thm_ThreeSum_LightSignedLeafBatch_meets
import Theorems.hex_18.hex_8e.Thm_ThreeSum_LightSignedLeafCell_meets
import Definitions.hex_4f.hex_b1.Def_WeightedCache3SUM_Alias_d9b8d9638683d951
import Theorems.hex_6c.hex_e2.Thm_ThreeSum_LightSignedLeafTable_meets
import Theorems.hex_34.hex_b0.Thm_ThreeSum_LightSignedLeaf_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_dc.hex_0b.Def_WeightedCache3SUM_Alias_8826bf5763f0492d
import Definitions.hex_c7.hex_4b.Def_WeightedCache3SUM_Alias_8c6e823b5fcef3e6
import Definitions.hex_14.hex_98.Def_WeightedCache3SUM_Alias_3b570d79c28763f9
import Definitions.hex_3f.hex_b2.Def_WeightedCache3SUM_Alias_2968a7144f4e39f0
import Definitions.hex_de.hex_a3.Def_WeightedCache3SUM_Alias_075817043fa4e845
import Theorems.hex_bf.hex_b1.Thm_ThreeSum_LightSourceBuild_Procs_meets
import Definitions.hex_96.hex_aa.Def_WeightedCache3SUM_Alias_bff01fd4b2900a53
import Definitions.hex_18.hex_03.Def_WeightedCache3SUM_Alias_8f9b8fc511f535d5
import Definitions.hex_f5.hex_b5.Def_WeightedCache3SUM_Alias_27f79aa230fbddf9
import Definitions.hex_37.hex_03.Def_WeightedCache3SUM_Alias_5b14bc7229a63f1e
import Definitions.hex_46.hex_fa.Def_WeightedCache3SUM_Alias_4bb45babfe810a30
import Definitions.hex_73.hex_34.Def_WeightedCache3SUM_Alias_5dbf6f5b0c2deb9c
import Definitions.hex_f5.hex_22.Def_WeightedCache3SUM_Alias_a076d5b93ecac4d9
import Theorems.hex_04.hex_5c.Thm_ThreeSum_LightSourceResidues_meets
import Definitions.hex_ac.hex_d8.Def_WeightedCache3SUM_Alias_ce5ff1e60c39fd21
import Definitions.hex_bf.hex_ec.Def_WeightedCache3SUM_Alias_e80b8f80e26e0eba
import Theorems.hex_18.hex_78.Thm_ThreeSum_LightSourceRowScan_count_zero
import Theorems.hex_f5.hex_63.Thm_ThreeSum_LightSourceRowScan_hash_zero
import Definitions.hex_45.hex_90.Def_WeightedCache3SUM_Alias_d4ec36c7dcd9fa6e
import Theorems.hex_c0.hex_28.Thm_ThreeSum_LightSourceStages_Procs_meets
import Theorems.hex_a6.hex_7b.Thm_ThreeSum_LightSourceStages_ZetaProcs_meets
import Definitions.hex_c3.hex_65.Def_WeightedCache3SUM_Alias_b9dca0c4b48e489f
import Theorems.hex_34.hex_a6.Thm_ThreeSum_LightSparseQuery_meets
import Definitions.hex_97.hex_d7.Def_WeightedCache3SUM_Alias_5c1e55e66cf081b7
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Definitions.hex_30.hex_5c.Def_WeightedCache3SUM_Alias_037fdff845f4735d
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Definitions.hex_7d.hex_22.Def_WeightedCache3SUM_Alias_66dd70707634c020
import Definitions.hex_fc.hex_48.Def_WeightedCache3SUM_Alias_cdc5e7727f35fd80
import Definitions.hex_37.hex_2b.Def_WeightedCache3SUM_Alias_de9d37b5900d1a92
import Definitions.hex_14.hex_0c.Def_WeightedCache3SUM_Alias_b5410f4bcc10d599
import Definitions.hex_d5.hex_84.Def_WeightedCache3SUM_Alias_faf0bf412734022a
import Theorems.hex_ca.hex_bd.Thm_ThreeSum_LightWeightedEnumeration_output_length
import Theorems.hex_94.hex_6d.Thm_ThreeSum_LightWeightedEnumeration_output_zero
import Theorems.hex_d1.hex_dd.Thm_ThreeSum_LightWeightedEnumeration_total_succ
import Theorems.hex_79.hex_35.Thm_ThreeSum_LightWeightedEnumeration_total_zero
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5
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
import Theorems.hex_ff.hex_40.Thm_ThreeSum_SourceBandBankLayout_At_of_kept
import Theorems.hex_cf.hex_38.Thm_ThreeSum_SourceBandBankLayout_word_mono
import Theorems.hex_76.hex_36.Thm_ThreeSum_SourceBandData_At_of_kept
import Theorems.hex_eb.hex_cd.Thm_ThreeSum_SourceBandLayout_len_le_cap
import Definitions.hex_b6.hex_59.Def_WeightedCache3SUM_Alias_78e5c19e1b3827d6
import Theorems.hex_32.hex_0c.Thm_ThreeSum_SourceBandPairSlices_left_end
import Theorems.hex_75.hex_c9.Thm_ThreeSum_SourceBandPairSlices_left_histogram
import Theorems.hex_89.hex_da.Thm_ThreeSum_SourceBandPairSlices_right_end
import Theorems.hex_f6.hex_98.Thm_ThreeSum_SourceBandPairSlices_right_histogram
import Theorems.hex_c9.hex_7d.Thm_ThreeSum_SourceBuckets_offset_zero
import Theorems.hex_2d.hex_eb.Thm_ThreeSum_SourceFlagProduct_product_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_b1.hex_fb.Thm_ThreeSum_SubsetStages_mem_suffix
import Theorems.hex_48.hex_d0.Thm_ThreeSum_SubsetStages_stageValue_all
import Theorems.hex_a5.hex_f5.Thm_ThreeSum_SubsetStages_stageValue_zero
import Theorems.hex_39.hex_0d.Thm_ThreeSum_SubsetStages_suffix_all
import Theorems.hex_2d.hex_8d.Thm_ThreeSum_SubsetStages_suffix_zero
import Theorems.hex_ca.hex_57.Thm_ThreeSum_SubsetTransport_reindex_map
import Theorems.hex_1e.hex_74.Thm_ThreeSum_Switch_mem_candidates
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.BlockCoefficientRows.mapRow_fin
attribute [local simp] ThreeSum.BlockCoefficientRows.occurrenceIndices_fin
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
attribute [local simp] ThreeSum.BlockSourceEncoding.modulus_cast
attribute [local simp] ThreeSum.BlockSourceFlags.candidateIndices_fin
attribute [local simp] ThreeSum.BlockSourceOccurrenceOrder.outputOccurrences_representative
attribute [local simp] ThreeSum.BoxStages.mem_prefix
attribute [local simp] ThreeSum.BoxStages.prefix_all
attribute [local simp] ThreeSum.BoxStages.prefix_zero
attribute [local simp] ThreeSum.BoxStages.stageValue_all
attribute [local simp] ThreeSum.BoxStages.stageValue_zero
attribute [local simp] ThreeSum.CyclicFold.asPolynomial_replicate_zero
attribute [local simp] ThreeSum.ExplicitLayers.leaves_length
attribute [local simp] ThreeSum.ExplicitLayers.missing_length
attribute [local simp] ThreeSum.ExplicitLayers.valueSum_zero
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_coeff
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_minus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_negate
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_plus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_shift
attribute [local simp] ThreeSum.Karatsuba.length_minus
attribute [local simp] ThreeSum.Karatsuba.length_negate
attribute [local simp] ThreeSum.Karatsuba.length_plus
attribute [local simp] ThreeSum.Karatsuba.length_shift
attribute [local simp] ThreeSum.Karatsuba.minus_getD
attribute [local simp] ThreeSum.Karatsuba.plus_getD
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightBoxSum.partialSum_length
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightLeafSum.partialSum_length
attribute [local simp] ThreeSum.LightSourceRowScan.count_zero
attribute [local simp] ThreeSum.LightSourceRowScan.hash_zero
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
attribute [local simp] ThreeSum.SourceBuckets.offset_zero
attribute [local simp] ThreeSum.SourceFlagProduct.product_zero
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
attribute [local simp] ThreeSum.Switch.mem_candidates
set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceBandBankStep
open Light GlobalEncoding BlockEncoding BlockCoefficientRows BlockSourceEncoding
open LocalCoverBounds SubsetAddress LightBlockSourceBatchLayout BlockSourceOccurrenceOrder
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightSourceBandBankStep
namespace Procs
theorem _root_.solution {pMain : ℕ} (C : Procs P pMain) {μ : ℕ → ℤ} {fL fR : ℕ → ℤ}
    {pair NL NR g p h J cut occ maps candidates histL histR base i : ℕ} {shift : ℤ}
    (H : SourceBandPairData.Stored μ fL fR pair NL NR g p (modulus h J) shift) (hw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + J * (512 * h) + 12 ≤ lim.depth) (hg : 0 < g) (hi : i < SourceBandPairSlices.count NL NR g)
    (hcut : cut ≤ J * (512 * h)) (hpair : SourceBandPairData.next pair NL NR g (modulus h J) ≤ base)
    (hocc : occ + LightBlockSourceCatalog.count h J * J ≤ base) (hmaps : maps + 2 * (512 * h) * scheduleSize h ≤ base)
    (hcandidates : candidates + scheduleSize h ≤ base)
    (hleft : histL + LightLocalCoverSchedule.rows h * localPrime h ≤ base)
    (hright : histR + LightLocalCoverSchedule.rows h * localPrime h ≤ base)
    (hspace :
      LightBlockSourceRetainedHost.space (work base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut) h J ≤
        lim.space)
    (hword : (word NL NR h J : ℤ) ≤ lim.word)
    (hoccRead :
      ∀ k < LightBlockSourceCatalog.count h J,
        ∀ j < J, μ (occ + k * J + j) = (occurrenceIndices (outputOccurrences (representative h J k)) j : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J, 512 * h, h, localPrime h, localBucketCap h, cut, modulus h J, occ, maps, candidates, histL, histR, pair, base,
        downsetCap (J * (512 * h)) cut, LightBlockSourceCatalog.count h J, i]
      μ (time h J cut)
      (fun _ ν =>
        LightBlockSourceCatalog.Stored ν h J base cut (p : ℤ) shift (SourceBandPartition.source NL g i)
            (fun t : Fin NL => fL t.val) (SourceBandPartition.source NR g i) (fun t : Fin NR => fR t.val) ∧
          Kept μ ν base) :=
  by
  have hm := modulus_pos h J
  have hc : 0 < LightBlockSourceCatalog.count h J := pow_pos (OutputDecodeRecords.schedule_pos h) J
  have hs : work base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut + (J * (512 * h) + 1) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hwork : work base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut ≤ lim.space := by omega
  have hbanks := banks_le_work base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut
  have hbanksAddr : (base : ℤ) + 2 * (LightBlockSourceCatalog.count h J : ℤ) ≤ lim.word :=
    (by exact_mod_cast hbanks.trans hwork : (base : ℤ) + 2 * (LightBlockSourceCatalog.count h J : ℤ) ≤ lim.space).trans
      hw
  have hbase2 : base + 2 ≤ lim.space := by unfold banks at hbanks; omega
  have hNL := BandPartition.size_le NL g
  have hNR := BandPartition.size_le NR g
  have hiN : i ≤ NL + NR := by unfold SourceBandPairSlices.count at hi; omega
  have hselWord : ((NL + NR + i + 6 : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by unfold word; omega)).trans hword
  have hsWord : (LightBlockSourceRetainedHost.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by unfold word; omega)).trans hword
  have h32 : (32 : ℤ) ≤ lim.word := by unfold word at hword; omega
  have hwidth : (J : ℤ) * (512 * (h : ℤ)) ≤ lim.word :=
    (by exact_mod_cast (show J * (512 * h) ≤ lim.space by omega) : (J : ℤ) * (512 * (h : ℤ)) ≤ lim.space).trans hw
  have hwidthNonneg : (0 : ℤ) ≤ (J : ℤ) * (512 * (h : ℤ)) := by positivity
  have hwidthPlus : (J * (512 * h) : ℤ) + 1 ≤ lim.word := by
    exact
      (by exact_mod_cast (show J * (512 * h) + 1 ≤ lim.space by omega) : (J * (512 * h) : ℤ) + 1 ≤ lim.space).trans hw
  have hstrideN : stride (J * (512 * h)) cut ≤ lim.space :=
    by
    have hp := Nat.le_mul_of_pos_left (stride (J * (512 * h)) cut) hc
    rw [BlockSourceCatalogCosts.work_address] at hwork
    nlinarith
  have hstrideExpr :
    5 * downsetCap (J * (512 * h)) cut + 2 * (J * (512 * h)) + 2 +
        2 * (J * (512 * h) + 1) * downsetCap (J * (512 * h)) cut ≤
      lim.space :=
    by simpa only [stride, family, Nat.mul_assoc] using hstrideN
  have hstrideZ :
    (5 : ℤ) * (downsetCap (J * (512 * h)) cut : ℤ) + 2 * (J * (512 * h) : ℤ) + 2 +
        2 * ((J * (512 * h) : ℤ) + 1) * (downsetCap (J * (512 * h)) cut : ℤ) ≤
      lim.word :=
    (by exact_mod_cast hstrideExpr :
          (5 : ℤ) * (downsetCap (J * (512 * h)) cut : ℤ) + 2 * (J * (512 * h) : ℤ) + 2 +
              2 * ((J * (512 * h) : ℤ) + 1) * (downsetCap (J * (512 * h)) cut : ℤ) ≤
            lim.space).trans
      hw
  have hcapNonneg : (0 : ℤ) ≤ (downsetCap (J * (512 * h)) cut : ℤ) := Int.natCast_nonneg _
  have hfamNonneg : (0 : ℤ) ≤ 2 * ((J * (512 * h) : ℤ) + 1) * (downsetCap (J * (512 * h)) cut : ℤ) := by positivity
  have hfamilyNonneg : (0 : ℤ) ≤ ((J * (512 * h) : ℤ) + 1) * (downsetCap (J * (512 * h)) cut : ℤ) := by positivity
  have hstrideAssoc :
    (5 : ℤ) * (downsetCap (J * (512 * h)) cut : ℤ) + 2 * (J * (512 * h) : ℤ) + 2 +
        2 * (((J * (512 * h) : ℤ) + 1) * (downsetCap (J * (512 * h)) cut : ℤ)) ≤
      lim.word :=
    by simpa only [mul_assoc] using hstrideZ
  have hmask := masks_le_work base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut
  have hmaskAddr :
    (banks base (LightBlockSourceCatalog.count h J) : ℤ) +
        (LightBlockSourceCatalog.count h J : ℤ) * (stride (J * (512 * h)) cut : ℤ) ≤
      lim.word :=
    (by exact_mod_cast hmask.trans hwork :
          (banks base (LightBlockSourceCatalog.count h J) : ℤ) +
              (LightBlockSourceCatalog.count h J : ℤ) * (stride (J * (512 * h)) cut : ℤ) ≤
            lim.space).trans
      hw
  have hmaskProdNonneg : (0 : ℤ) ≤ (LightBlockSourceCatalog.count h J : ℤ) * (stride (J * (512 * h)) cut : ℤ) := by
    positivity
  have hbits :
    maskBase base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut + downsetCap (J * (512 * h)) cut ≤
      lim.space :=
    by unfold work rowOut bitBase at hwork; omega
  have hrow : bitBase base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut + J * (512 * h) ≤ lim.space :=
    by
    unfold work rowOut at hwork
    omega
  have hrowZ :
    (bitBase base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut : ℤ) + (J * (512 * h) : ℤ) ≤ lim.word :=
    (by exact_mod_cast hrow :
          (bitBase base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut : ℤ) + (J * (512 * h) : ℤ) ≤
            lim.space).trans
      hw
  have hworkN : rowOut base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut + 2 ≤ lim.space := hwork
  have hsrcL := (SourceBandPairSlices.left_end pair NL NR g (modulus h J) i).trans hpair
  have hsrcR := (SourceBandPairSlices.right_end pair NL NR g (modulus h J) i).trans hpair
  apply Meets.of_body C.main
  unfold body time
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
    |
      refine
        _root_.Light.Ends.callToThen
          ((LightSourceBandHistSelect.meets (d := d + 1) C.select H hw hm hpair hbase2 hselWord) _ (by omega)) ?_ ?_ ?_
          ?_
    |
      refine
        _root_.Light.Ends.callToThen
          (LightSourceBandHistSelect.meets (d := d + 1) C.select H hw hm hpair hbase2 hselWord) ?_ ?_ ?_ ?_
    on_goal -1 =>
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
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    on_goal -1 => (rintro unused ν ⟨headL, headR, kept⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (J * (512 * h) : ℕ) ?_ ?_ ?_
    on_goal -1 =>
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
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (stride (J * (512 * h)) cut : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, stride, family, mul_assoc]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [stride, family, mul_assoc] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, stride, family, mul_assoc] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (banks base (LightBlockSourceCatalog.count h J) : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, banks]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [banks] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, banks] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine
      _root_.Light.Ends.setToThen (maskBase base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, maskBase, slot]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [maskBase, slot] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, maskBase, slot] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine
      _root_.Light.Ends.setToThen (bitBase base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, bitBase]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [bitBase] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, bitBase] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine
      _root_.Light.Ends.setToThen (rowOut base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, rowOut]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [rowOut] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, rowOut] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (work base (LightBlockSourceCatalog.count h J) (J * (512 * h)) cut : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, work]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [work] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, work] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  have H' := H.of_kept hm kept hpair
  have hcover' := hcover.of_kept kept hmaps hcandidates hleft hright
  have hrows :
    ∀ k < LightBlockSourceCatalog.count h J,
      ∀ j < J, ν (occ + k * J + j) = (occurrenceIndices (outputOccurrences (representative h J k)) j : ℤ) :=
    by
    intro k hk j hj
    have hp := Nat.mul_le_mul_right J (show k + 1 ≤ LightBlockSourceCatalog.count h J by omega)
    exact (kept _ (by nlinarith)).trans (hoccRead k hk j hj)
  have hlenL := (SourceBandLayout.len_le_cap NL g i).trans (min_le_left _ _)
  have hlenR := (SourceBandLayout.len_le_cap NR g i).trans (min_le_left _ _)
  have hword' := (Int.ofNat_le.mpr (SourceBandBankLayout.word_mono (h := h) (J := J) hlenL hlenR)).trans hsWord
  have hrun :=
    C.batch.meets (d := d + 1) (μ := ν) (cut := cut) (p := p) (shift := shift) (occ := occ) (maps := maps)
      (candidates := candidates) (histL := histL) (histR := histR) (sourceHistL :=
      SourceBandPairSlices.histLeft pair NL NR g (modulus h J) i) (sourceHistR :=
      SourceBandPairSlices.histRight pair NL NR g (modulus h J) i) (base := base) (count :=
      LightBlockSourceCatalog.count h J) (SourceBandPartition.source NL g i) (fun t : Fin NL => fL t.val)
      (SourceBandPartition.source NR g i) (fun t : Fin NR => fR t.val) (representative h J)
      (fun j => fL (BandPartition.start g i + j)) (fun j => fR (BandPartition.start g i + j))
      (SourceBandPartition.equiv NL g i) (SourceBandPartition.equiv NR g i) hw (by omega) hcut hocc hmaps hcandidates
      hleft hright hsrcL hsrcR hspace hword' (fun _ => rfl) (fun _ => rfl)
      (SourceBandPairSlices.left_histogram H'.toData hg) (SourceBandPairSlices.right_histogram H'.toData hg) hrows
      hcover'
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
    | refine _root_.Light.Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hrun ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, headL, headR]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [headL, headR] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, headL, headR] <;> omega)
    on_goal -1 => (rintro result ν' ⟨stored, kept'⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  exact ⟨stored, fun a ha => (kept' a ha).trans (kept a ha)⟩
end Procs
end ThreeSum.LightSourceBandBankStep
