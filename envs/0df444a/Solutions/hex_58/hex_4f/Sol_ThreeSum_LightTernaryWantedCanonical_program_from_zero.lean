-- Prove2me | solution 1 for ThreeSum.LightTernaryWantedCanonical.program_from_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:23:49.938193+00:00
-- url     : https://prove2.me/submissions/fefcaa41-48ea-46d0-969f-857cf09fb195

import Definitions.hex_12.hex_2a.Def_Submission_ThreeSum_TernaryWantedLittleEndian
import Definitions.hex_8d.hex_5a.Def_Submission_ThreeSum_LightSignedFiniteTable
import Definitions.hex_91.hex_ef.Def_Submission_ThreeSum_LightTernaryDivide
import Definitions.hex_69.hex_a7.Def_Submission_ThreeSum_LightResidues
import Definitions.hex_37.hex_9d.Def_Submission_ThreeSum_WantedPairs
import Definitions.hex_82.hex_d3.Def_Submission_ThreeSum_LightTernaryWantedCanonical
import Theorems.hex_0f.hex_8a.Thm_ThreeSum_LightTernaryWantedCanonical_time_bound
import Theorems.hex_90.hex_0d.Thm_ThreeSum_LightTernaryWantedCanonical_program_meets
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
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
import Theorems.hex_16.hex_78.Thm_ThreeSum_LightBalancedOffset_program_meets
import Theorems.hex_92.hex_1e.Thm_ThreeSum_LightBalancedOffset_time_bound
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_c7.hex_66.Thm_ThreeSum_LightFiniteTable_program_meets
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_1a.hex_1c.Thm_ThreeSum_LightKaratsuba_time_bound
import Theorems.hex_ba.hex_e2.Thm_ThreeSum_LightKaratsuba_window_sub
import Theorems.hex_c0.hex_ad.Thm_ThreeSum_LightLocalKeyRow_time_bound
import Theorems.hex_fb.hex_62.Thm_ThreeSum_LightLocalKeys_time_bound
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_6b.hex_e2.Thm_ThreeSum_LightOriginalOffset_program_meets
import Definitions.hex_1b.hex_50.Def_WeightedCache3SUM_Alias_957e2f25efb6cbcf
import Theorems.hex_03.hex_ca.Thm_ThreeSum_LightOutputDecodeDivide_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_15.hex_52.Thm_ThreeSum_LightResidueHistogram_time_bound
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_bc.hex_a7.Thm_ThreeSum_LightSignedFiniteTable_program_meets
import Theorems.hex_dc.hex_21.Thm_ThreeSum_LightTernaryDivide_time_bound
import Theorems.hex_1a.hex_09.Thm_ThreeSum_OneHotMask_extend_fin
import Theorems.hex_56.hex_8b.Thm_ThreeSum_OneHotMask_mem_natPositions
import Theorems.hex_c9.hex_7d.Thm_ThreeSum_SourceBuckets_offset_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_df.hex_35.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_append
import Theorems.hex_0b.hex_d3.Thm_ThreeSum_TernaryWantedCanonicalPairs_rowCells_length
import Theorems.hex_33.hex_5b.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_length
import Theorems.hex_b1.hex_ec.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_succ
import Theorems.hex_41.hex_1c.Thm_ThreeSum_TernaryWantedCanonical_codeLimit_base
import Theorems.hex_df.hex_74.Thm_ThreeSum_TernaryWantedCanonical_codeLimit_child
import Theorems.hex_13.hex_01.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_length
import Theorems.hex_ae.hex_f8.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_succ
import Theorems.hex_1b.hex_ee.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_length
import Theorems.hex_fa.hex_cc.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_succ
import Theorems.hex_02.hex_eb.Thm_ThreeSum_TernaryWantedRadix_child_target_bound
import Theorems.hex_20.hex_34.Thm_ThreeSum_TernaryWantedRadix_codeLimit_base
import Theorems.hex_fd.hex_d3.Thm_ThreeSum_TernaryWantedRadix_codeLimit_child
import Theorems.hex_76.hex_69.Thm_ThreeSum_TernaryWantedRadix_localBucket_eq_of_emod
import Theorems.hex_d7.hex_36.Thm_ThreeSum_TernaryWantedRadix_mem_localBucket
import Theorems.hex_01.hex_4f.Thm_ThreeSum_TernaryWantedRadix_wantedCodes_length
import Theorems.hex_6e.hex_d7.Thm_ThreeSum_TernaryWantedRadix_wantedCodes_succ
import Theorems.hex_de.hex_be.Thm_ThreeSum_TernaryWantedRadix_wantedOutputs_length_le
import Theorems.hex_6b.hex_a9.Thm_ThreeSum_WantedPairs_count_zero
import Theorems.hex_c2.hex_01.Thm_ThreeSum_WantedPairs_pairs_zero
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
attribute [local simp] ThreeSum.OneHotMask.extend_fin
attribute [local simp] ThreeSum.OneHotMask.mem_natPositions
attribute [local simp] ThreeSum.SourceBuckets.offset_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryWantedCanonical.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_append
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.rowCells_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedLittleEndian.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedRadix.mem_localBucket
attribute [local simp] ThreeSum.WantedPairs.count_zero
attribute [local simp] ThreeSum.WantedPairs.pairs_zero



set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryWantedCanonical
open Light
open TernaryWantedRadix (localBucket mem_localBucket localBucket_eq_of_emod wantedOutputs wantedOutputs_length_le child_target_bound codeLimit codeLimit_base codeLimit_child)
open TernaryWantedLittleEndian (wantedCodes wantedCodes_length wantedCodes_succ encode)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
variable {lim : Limits} {Prog : Program} {d : ℕ}
namespace ThreeSum.LightTernaryWantedCanonical
theorem _root_.solution {P R S C V work J d : ℕ} {raws : List ℤ} {words maps : List ℕ}
    (hp : 2 ≤ P) (hN : 1 ≤ raws.length) (hR : 1 ≤ R) (hS : 1 ≤ S) (hC : 1 ≤ C)
    (hcap : ∀ x, (localBucket (P : ℤ) raws x).length ≤ C)
    (hraw : ∀ i < raws.length, |raws.getD i 0| ≤ (V : ℤ))
    (hwords : ∀ i < raws.length, words.getD i 0 < R)
    (hmaps : ∀ i < raws.length, maps.getD i 0 < S)
    (hRW : (R : ℤ) ≤ lim.word) (hSW : (S : ℤ) ≤ lim.word)
    (hNW : (raws.length : ℤ) ≤ lim.word) (F : Emod.Pre lim P (2*V) work)
    (x : ℤ) (original dst : ℕ) (μ : ℕ → ℤ)
    (hx : |x| ≤ (V : ℤ)) (hc : (((2*R)^J : ℕ) : ℤ) ≤ lim.word)
    (hm : (((2*S)^J : ℕ) : ℤ) ≤ lim.word)
    (ho : (original : ℤ) ≤ lim.word) (hJ : (J : ℤ) ≤ lim.word)
    (hs : dst+3*C^J ≤ work) (hd : d+J+3 ≤ lim.depth) :
    Meets lim (program P R S raws words maps) 0 d [J,x,0,1,0,1,original,dst,work] μ
      ((overhead P V+stepCost V+40)*(J+1)*C^J)
      (fun r ν => r=((dst+3*(wantedCodes (P : ℤ) raws words maps J x R S 0 1 0 1).length : ℕ) : ℤ) ∧
        r ≤ ((dst+3*C^J : ℕ) : ℤ) ∧
        Seg ν dst (rowCells original (wantedCodes (P : ℤ) raws words maps J x R S 0 1 0 1)) ∧
        Kept μ ν dst) := by
  have h := program_meets hp hN hR hS hC hcap hraw hwords hmaps hRW hSW hNW F
    x 0 1 0 1 original dst μ hx (by simpa [codeLimit] using hc)
      (by simpa [codeLimit] using hm) ho hJ hs hd
  apply h.mono (time_bound P C V hC J)
  rintro r ν ⟨hr,hseg,hkeep⟩
  refine ⟨hr,?_,hseg,hkeep⟩
  have hlen : (wantedCodes (P : ℤ) raws words maps J x R S 0 1 0 1).length ≤ C^J := by
    simpa only [wantedCodes_length] using wantedOutputs_length_le (P : ℤ) raws C hcap J x
  rw [hr]
  exact_mod_cast (show dst+3*(wantedCodes (P : ℤ) raws words maps J x R S 0 1 0 1).length ≤ dst+3*C^J by omega)
end ThreeSum.LightTernaryWantedCanonical
