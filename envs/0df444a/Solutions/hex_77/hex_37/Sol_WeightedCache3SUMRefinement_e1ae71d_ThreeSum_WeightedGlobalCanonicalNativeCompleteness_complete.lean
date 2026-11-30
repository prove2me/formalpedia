-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCanonicalNativeCompleteness.complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:53:32.924618+00:00
-- url     : https://prove2.me/submissions/9ff73b2f-acae-429e-be0b-2df967d82cb1

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_5c.hex_21.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryCanonicalTupleCodes
import Definitions.hex_8c.hex_88.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryCanonicalNativeCompleteness
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_76.hex_e2.Thm_P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
import Theorems.hex_21.hex_52.Thm_P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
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
import Theorems.hex_b6.hex_2e.Thm_ThreeSum_CyclicFold_asPolynomial_replicate_zero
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
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_ba.hex_e2.Thm_ThreeSum_LightKaratsuba_window_sub
import Theorems.hex_bf.hex_62.Thm_ThreeSum_LightPolynomialCoefficient_raw_zero
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Theorems.hex_6d.hex_b9.Thm_ThreeSum_LightTernaryBankAssembly_program_length
import Theorems.hex_3a.hex_2c.Thm_ThreeSum_LightTernaryBankStages_program_length
import Theorems.hex_c1.hex_fc.Thm_ThreeSum_LightTernaryCountFrontend_main
import Theorems.hex_79.hex_23.Thm_ThreeSum_LightTernaryCountFrontend_prepared
import Theorems.hex_88.hex_ec.Thm_ThreeSum_LightTernaryCountFrontend_program_length
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_b6.hex_7d.Thm_ThreeSum_LightTernaryCountFrontend_rows
import Theorems.hex_95.hex_8f.Thm_ThreeSum_LightTernaryEnumeration_output_length
import Theorems.hex_da.hex_6e.Thm_ThreeSum_LightTernaryEnumeration_output_zero
import Theorems.hex_99.hex_36.Thm_ThreeSum_LightTernaryFrozenQuery_queryTime_zero
import Theorems.hex_fc.hex_22.Thm_ThreeSum_LightTernaryGroupedBanks_program_length
import Theorems.hex_e0.hex_02.Thm_ThreeSum_LightTernaryNearEnumeration_branchOutput_length
import Theorems.hex_be.hex_2c.Thm_ThreeSum_LightTernaryNearEnumeration_output_length
import Theorems.hex_0e.hex_00.Thm_ThreeSum_LightTernaryNearPair_program_length
import Theorems.hex_f1.hex_63.Thm_ThreeSum_LightTernaryNearSetup_program_length
import Theorems.hex_88.hex_bf.Thm_ThreeSum_LightTernaryPreparedWanted_program_length
import Theorems.hex_6d.hex_63.Thm_ThreeSum_LightTernarySourceCountHost_args_length
import Theorems.hex_66.hex_6e.Thm_ThreeSum_LightTernarySourceCountHost_callArgs_cost
import Theorems.hex_d4.hex_37.Thm_ThreeSum_LightTernarySourceCountHost_libraries_length
import Theorems.hex_13.hex_dd.Thm_ThreeSum_LightTernarySourceCountHost_program_length
import Theorems.hex_b4.hex_82.Thm_ThreeSum_LightTernarySourceCountHost_sourceArgs_length
import Theorems.hex_a0.hex_ee.Thm_ThreeSum_LightTernarySourceCountHost_source_length
import Theorems.hex_b5.hex_d8.Thm_ThreeSum_LightTernarySourceCountHost_sources_length
import Theorems.hex_f3.hex_f8.Thm_ThreeSum_LightTernaryWantedQuery_program_length
import Theorems.hex_4d.hex_05.Thm_ThreeSum_LightTernaryWantedRows_program_length
import Theorems.hex_2e.hex_aa.Thm_ThreeSum_LightTernaryWeightedHistogram_total_zero
import Theorems.hex_f5.hex_9e.Thm_ThreeSum_LightTernaryWeightedSum_sum_zero
import Theorems.hex_5b.hex_8d.Thm_ThreeSum_LocalGraph_edge_data
import Theorems.hex_1a.hex_09.Thm_ThreeSum_OneHotMask_extend_fin
import Theorems.hex_56.hex_8b.Thm_ThreeSum_OneHotMask_mem_natPositions
import Theorems.hex_c9.hex_7d.Thm_ThreeSum_SourceBuckets_offset_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_42.hex_be.Thm_ThreeSum_TernaryBankEnumeration_wordList_sum
import Theorems.hex_06.hex_2e.Thm_ThreeSum_TernaryBankStageModel_forwardStage_zero
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_f1.hex_86.Thm_ThreeSum_TernaryCoverLocal_edge_data
import Theorems.hex_5e.hex_f7.Thm_ThreeSum_TernaryCoverRegularity_left_mapEdge
import Theorems.hex_cd.hex_34.Thm_ThreeSum_TernaryCoverRegularity_left_swapEdge
import Theorems.hex_90.hex_54.Thm_ThreeSum_TernaryCoverRegularity_mapEdge_symm
import Theorems.hex_e2.hex_12.Thm_ThreeSum_TernaryCoverRegularity_output_mapEdge
import Theorems.hex_e8.hex_07.Thm_ThreeSum_TernaryCoverRegularity_reindex_symm
import Theorems.hex_d6.hex_19.Thm_ThreeSum_TernaryCoverRegularity_right_mapEdge
import Theorems.hex_cd.hex_a1.Thm_ThreeSum_TernaryCoverRegularity_right_swapEdge
import Theorems.hex_d8.hex_c4.Thm_ThreeSum_TernaryCoverRegularity_swapEdge_swapEdge
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_16.hex_60.Thm_ThreeSum_TernaryFrozenQueryStages_coords_zero
import Theorems.hex_0a.hex_61.Thm_ThreeSum_TernaryFrozenQueryStages_stageValue_zero
import Theorems.hex_3f.hex_0d.Thm_ThreeSum_TernaryNearEnumeration_codes_length
import Theorems.hex_f0.hex_1f.Thm_ThreeSum_TernaryNearEnumeration_mem_digits
import Theorems.hex_a0.hex_d9.Thm_ThreeSum_TernarySignedDigits_carryNat_zero
import Theorems.hex_42.hex_e9.Thm_ThreeSum_TernarySignedReduction_mem_carryCatalog
import Theorems.hex_66.hex_98.Thm_ThreeSum_TernarySourceHostModel_mem_records
import Theorems.hex_df.hex_35.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_append
import Theorems.hex_0b.hex_d3.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_length
import Theorems.hex_33.hex_5b.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_length
import Theorems.hex_13.hex_01.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_length
import Theorems.hex_1b.hex_ee.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_length
import Theorems.hex_d7.hex_36.Thm_ThreeSum_TernaryWantedRadix_mem_localBucket
import Theorems.hex_6b.hex_a9.Thm_ThreeSum_WantedPairs_count_zero
import Theorems.hex_c2.hex_01.Thm_ThreeSum_WantedPairs_pairs_zero
import Theorems.hex_94.hex_07.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedAddresses_codes_length
import Theorems.hex_5b.hex_51.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankEnumeration_mem_bank
import Theorems.hex_4e.hex_02.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankEnumeration_wordList_cost
import Theorems.hex_9b.hex_c8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankEnumeration_wordList_length
import Theorems.hex_25.hex_81.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_one
import Theorems.hex_7b.hex_6f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_two
import Theorems.hex_64.hex_fa.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_digitCost_zero
import Theorems.hex_b1.hex_ee.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_mem_digits
import Theorems.hex_52.hex_5d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalBank_mem_bank
import Theorems.hex_6d.hex_e4.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalBank_mem_nearWords
import Theorems.hex_df.hex_0a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalCanonicalTupleCodes_canonical_code
import Theorems.hex_be.hex_3a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalCanonicalTupleCodes_digit_cast
import Theorems.hex_a1.hex_c7.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalGoodOutputCatalog_mapCodes_length
import Theorems.hex_e1.hex_cf.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalGoodOutputCatalog_mem_records
import Theorems.hex_ab.hex_d7.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalGoodOutputCatalog_raws_length
import Theorems.hex_de.hex_cb.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalGoodOutputCatalog_wordCodes_length
import Theorems.hex_ea.hex_e2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalNativeTupleWitness_tuple_witness
import Theorems.hex_f0.hex_f7.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalRepeatedWords_canonical_adds
import Theorems.hex_4e.hex_18.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalTupleDictionaryLookup_triple_lookup
import Theorems.hex_c1.hex_e2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalTupleWantedLookup_wanted_lookup
import Theorems.hex_91.hex_6e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearBankEnumeration_mem_nearWords
import Theorems.hex_18.hex_35.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_codes_length
import Theorems.hex_82.hex_49.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_mem_digits
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] P2M_ThreeSum_TernaryCoverRegularity_mapEdge_symm__4d2d267acd4d
attribute [local simp] P2M_ThreeSum_TernaryCoverRegularity_reindex_symm__dc387cbb7851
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
attribute [local simp] ThreeSum.CyclicFold.asPolynomial_replicate_zero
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
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightKaratsuba.window_sub
attribute [local simp] ThreeSum.LightPolynomialCoefficient.raw_zero
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero
attribute [local simp] ThreeSum.LightTernaryBankAssembly.program_length
attribute [local simp] ThreeSum.LightTernaryBankStages.program_length
attribute [local simp] ThreeSum.LightTernaryCountFrontend.main
attribute [local simp] ThreeSum.LightTernaryCountFrontend.prepared
attribute [local simp] ThreeSum.LightTernaryCountFrontend.program_length
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightTernaryCountFrontend.rows
attribute [local simp] ThreeSum.LightTernaryEnumeration.output_length
attribute [local simp] ThreeSum.LightTernaryEnumeration.output_zero
attribute [local simp] ThreeSum.LightTernaryFrozenQuery.queryTime_zero
attribute [local simp] ThreeSum.LightTernaryGroupedBanks.program_length
attribute [local simp] ThreeSum.LightTernaryNearEnumeration.branchOutput_length
attribute [local simp] ThreeSum.LightTernaryNearEnumeration.output_length
attribute [local simp] ThreeSum.LightTernaryNearPair.program_length
attribute [local simp] ThreeSum.LightTernaryNearSetup.program_length
attribute [local simp] ThreeSum.LightTernaryPreparedWanted.program_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.args_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.callArgs_cost
attribute [local simp] ThreeSum.LightTernarySourceCountHost.libraries_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.program_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.sourceArgs_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.source_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.sources_length
attribute [local simp] ThreeSum.LightTernaryWantedQuery.program_length
attribute [local simp] ThreeSum.LightTernaryWantedRows.program_length
attribute [local simp] ThreeSum.LightTernaryWeightedHistogram.total_zero
attribute [local simp] ThreeSum.LightTernaryWeightedSum.sum_zero
attribute [local simp] ThreeSum.OneHotMask.extend_fin
attribute [local simp] ThreeSum.OneHotMask.mem_natPositions
attribute [local simp] ThreeSum.SourceBuckets.offset_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_sum
attribute [local simp] ThreeSum.TernaryBankStageModel.forwardStage_zero
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.left_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.mapEdge_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.output_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.reindex_symm
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_mapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.right_swapEdge
attribute [local simp] ThreeSum.TernaryCoverRegularity.swapEdge_swapEdge
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.coords_zero
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.stageValue_zero
attribute [local simp] ThreeSum.TernaryNearEnumeration.codes_length
attribute [local simp] ThreeSum.TernaryNearEnumeration.mem_digits
attribute [local simp] ThreeSum.TernarySignedDigits.carryNat_zero
attribute [local simp] ThreeSum.TernarySignedReduction.mem_carryCatalog
attribute [local simp] ThreeSum.TernarySourceHostModel.mem_records
attribute [local simp] ThreeSum.TernaryWantedCanonical.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_append
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedLittleEndian.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedRadix.mem_localBucket
attribute [local simp] ThreeSum.WantedPairs.count_zero
attribute [local simp] ThreeSum.WantedPairs.pairs_zero
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedAddresses.codes_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankEnumeration.mem_bank
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankEnumeration.wordList_cost
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankEnumeration.wordList_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_one
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_two
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_zero
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.mem_digits
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalBank.mem_bank
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalBank.mem_nearWords
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalGoodOutputCatalog.mapCodes_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalGoodOutputCatalog.mem_records
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalGoodOutputCatalog.raws_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalGoodOutputCatalog.wordCodes_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearBankEnumeration.mem_nearWords
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearEnumeration.codes_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedNearEnumeration.mem_digits



set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCanonicalNativeCompleteness
open Finset TernaryJointType WeightedGlobalLocalParameters TernaryCoverLocal WeightedGlobalCoverGoodMaps
open WeightedGlobalNativeCoverWitness TernaryExtensionEncoding TernaryFixedDictionaries
open TernaryCanonicalDictionaries LightTernarySourceHost WeightedGlobalRepeatedWords
set_option maxHeartbeats 4000000
variable {p m F r : ℕ} [Fact p.Prime]
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCanonicalNativeCompleteness
theorem _root_.solution (maps : Fin F→Weight m p) (B τ : ℕ)
    (hcover : ∀ a b : ZMod p, ∃ i, WeightedGlobalCoverFrequency.Covers m p B τ (maps i) (a,b))
    (a b : Fin r→ZMod p) :
    ∃ occ : Fin r→Fin F, ∃ e : Fin r→ActualEdge m, ∃ jL jR : ℕ,
      jL<(records (α := fixedAlpha m) false maps B).length^r ∧
      jR<(records (α := fixedAlpha m) true maps B).length^r ∧
      dictionary ((records (α := fixedAlpha m) false maps B).map (native false maps)) p r jL=(coefficientCode a : ℤ) ∧
      dictionary ((records (α := fixedAlpha m) true maps B).map (native true maps)) p r jR=(coefficientCode b : ℤ) ∧
      dictionary ((records (α := fixedAlpha m) false maps B).map wordCode) (4^(fixedLength m)) r jL=
        (TernaryCodeSemantics.address (canonical (fun i => left (e i))) : ℤ) ∧
      dictionary ((records (α := fixedAlpha m) true maps B).map wordCode) (4^(fixedLength m)) r jR=
        (TernaryCodeSemantics.address (canonical (fun i => right (e i))) : ℤ) ∧
      dictionary ((records (α := fixedAlpha m) false maps B).map mapCode) F r jL=(bankId occ : ℤ) ∧
      dictionary ((records (α := fixedAlpha m) true maps B).map mapCode) F r jR=(bankId occ : ℤ) ∧
      (TernaryCodeSemantics.address (canonical (fun i => output (e i))),bankId occ)∈
        TernaryWantedLittleEndian.wantedCodes (p : ℤ)
          (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
          (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) r (coefficientCode (a+b) : ℤ)
          (4^(fixedLength m)) F 0 1 0 1 ∧
      TernaryConvolution.Adds (canonical (fun i => left (e i)))
        (canonical (fun i => right (e i))) (canonical (fun i => output (e i))) := by
  classical
  obtain ⟨occ,e,hL,hR,hO,ha,hb,hq⟩ := WeightedGlobalNativeTupleWitness.tuple_witness maps B τ hcover a b
  obtain ⟨jL,hjL,hl0,hl1,hl2⟩ := WeightedGlobalTupleDictionaryLookup.triple_lookup _ _ _ hL
    (native false maps) wordCode mapCode p (4^(fixedLength m)) F
  obtain ⟨jR,hjR,hr0,hr1,hr2⟩ := WeightedGlobalTupleDictionaryLookup.triple_lookup _ _ _ hR
    (native true maps) wordCode mapCode p (4^(fixedLength m)) F
  have hwordL : Radix.positionalHash ((4^(fixedLength m) : ℕ) : ℤ) wordCode
      (List.ofFn fun i => leftRecord (occ i) (e i))=
        (TernaryCodeSemantics.address (canonical (fun i => left (e i))) : ℤ) :=
    WeightedGlobalCanonicalTupleCodes.canonical_code (fun s : SourceRecord (fixedLength m) (fixedAlpha m) (Fin F) => s.2.val) _
  have hwordR : Radix.positionalHash ((4^(fixedLength m) : ℕ) : ℤ) wordCode
      (List.ofFn fun i => rightRecord (occ i) (e i))=
        (TernaryCodeSemantics.address (canonical (fun i => right (e i))) : ℤ) :=
    WeightedGlobalCanonicalTupleCodes.canonical_code (fun s : SourceRecord (fixedLength m) (fixedAlpha m) (Fin F) => s.2.val) _
  have hmapL : Radix.positionalHash (F : ℤ) mapCode
      (List.ofFn fun i => leftRecord (occ i) (e i))=(bankId occ : ℤ) := by
    unfold TernaryCanonicalDictionaries.mapCode
    simpa only [bankId,List.map_ofFn,Function.comp_def,TernaryCanonicalDictionaries.mapCode,leftRecord,Prod.fst] using
      WeightedGlobalCanonicalTupleCodes.digit_cast F
        (fun s : SourceRecord (fixedLength m) (fixedAlpha m) (Fin F) =>
          (Fintype.equivFin (Fin F) s.1).val) (List.ofFn fun i => leftRecord (occ i) (e i))
  have hmapR : Radix.positionalHash (F : ℤ) mapCode
      (List.ofFn fun i => rightRecord (occ i) (e i))=(bankId occ : ℤ) := by
    unfold TernaryCanonicalDictionaries.mapCode
    simpa only [bankId,List.map_ofFn,Function.comp_def,TernaryCanonicalDictionaries.mapCode,rightRecord,Prod.fst] using
      WeightedGlobalCanonicalTupleCodes.digit_cast F
        (fun s : SourceRecord (fixedLength m) (fixedAlpha m) (Fin F) =>
          (Fintype.equivFin (Fin F) s.1).val) (List.ofFn fun i => rightRecord (occ i) (e i))
  refine ⟨occ,e,jL,jR,hjL,hjR,hl0.trans ha,hr0.trans hb,hl1.trans hwordL,
    hr1.trans hwordR,hl2.trans hmapL,hr2.trans hmapR,?_,?_⟩
  · change (List.ofFn (outputRecord occ e))∈_ at hO
    change Radix.positionalHash (p : ℤ) (WeightedGlobalGoodOutputCatalog.key maps)
      (List.ofFn (outputRecord occ e))=(coefficientCode (a+b) : ℤ) at hq
    have hw := WeightedGlobalTupleWantedLookup.wanted_lookup _ _ r hO p ((Fact.out : p.Prime).ne_zero)
      (WeightedGlobalGoodOutputCatalog.key maps)
      (fun s => TernaryCodeSemantics.address s.2.val)
      (fun s => (Fintype.equivFin (Fin F) s.1).val)
      (4^(fixedLength m)) F (coefficientCode (a+b) : ℤ) (by rw [hq,sub_self]; exact dvd_zero _)
    have hwcode : Nat.ofDigits (4^(fixedLength m))
        ((List.ofFn (outputRecord occ e)).map fun s => TernaryCodeSemantics.address s.2.val)=
        TernaryCodeSemantics.address (canonical (fun i => output (e i))) := by
      apply Int.ofNat_inj.mp
      rw [← WeightedGlobalCanonicalTupleCodes.digit_cast]
      exact WeightedGlobalCanonicalTupleCodes.canonical_code (fun s : WeightedGlobalGoodOutputCatalog.Record m (Fin F) => s.2.val) _
    have hgcode : Nat.ofDigits F
        ((List.ofFn (outputRecord occ e)).map fun s => (Fintype.equivFin (Fin F) s.1).val)=bankId occ := by
      simp only [List.map_ofFn,Function.comp_def,outputRecord,bankId,Prod.fst]
    simpa only [WeightedGlobalGoodOutputCatalog.raws,WeightedGlobalGoodOutputCatalog.wordCodes,
      WeightedGlobalGoodOutputCatalog.mapCodes,hwcode,hgcode] using hw
  · exact canonical_adds _ _ _ (fun i => (edge_data (e i)).2.2.2)
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalCanonicalNativeCompleteness
