-- Prove2me | solution 1 for ThreeSum.LightCoverKeys.Procs.meets_with_masks_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T13:58:26.380774+00:00
-- url     : https://prove2.me/submissions/6f5c8a03-9689-43b3-9ca5-b7bb4ea6455f

import Definitions.hex_94.hex_08.Def_Submission_ThreeSum_LightLocalCoverRetention
import Definitions.hex_c5.hex_68.Def_Submission_ThreeSum_LightGlobalKeys
import Definitions.hex_37.hex_a0.Def_Submission_ThreeSum_LightCoverKeys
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
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_6e.hex_dc.Def_WeightedCache3SUM_Alias_f318d8b49c9fc733
import Definitions.hex_1c.hex_42.Def_WeightedCache3SUM_Alias_2b9c97c844160a97
import Theorems.hex_55.hex_aa.Thm_ThreeSum_LightCoverSelect_Procs_meets
import Theorems.hex_d4.hex_70.Thm_ThreeSum_LightCoverSelect_meets
import Definitions.hex_db.hex_3a.Def_WeightedCache3SUM_Alias_7c6295bca57f98dc
import Theorems.hex_5e.hex_85.Thm_ThreeSum_LightGlobalKeys_Procs_meets
import Definitions.hex_c0.hex_fc.Def_WeightedCache3SUM_Alias_188c0aebc110975b
import Theorems.hex_2b.hex_67.Thm_ThreeSum_LightHashHistogram_Procs_meets
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Definitions.hex_d6.hex_e3.Def_WeightedCache3SUM_Alias_9f151fd16c06b1ef
import Definitions.hex_29.hex_36.Def_WeightedCache3SUM_Alias_2311045817689c86
import Definitions.hex_dd.hex_db.Def_WeightedCache3SUM_Alias_d5eaa25d4585cc6b
import Definitions.hex_6a.hex_e1.Def_WeightedCache3SUM_Alias_da105011ac4dcdd4
import Definitions.hex_b9.hex_e2.Def_WeightedCache3SUM_Alias_942628883105a84f
import Definitions.hex_05.hex_9a.Def_WeightedCache3SUM_Alias_8622643736b2cec4
import Definitions.hex_6e.hex_84.Def_WeightedCache3SUM_Alias_04fc0611b78e7896
import Definitions.hex_be.hex_f1.Def_WeightedCache3SUM_Alias_d3fb44062fe6c749
import Theorems.hex_1e.hex_08.Thm_ThreeSum_LightLocalCoverRetention_base_le_nextFree
import Theorems.hex_a8.hex_57.Thm_ThreeSum_LightLocalCoverRetention_data_of_kept
import Theorems.hex_1d.hex_43.Thm_ThreeSum_LightLocalCoverRetention_header_of_kept
import Theorems.hex_01.hex_81.Thm_ThreeSum_LightLocalCoverRetention_indices_of_kept
import Theorems.hex_ac.hex_b1.Thm_ThreeSum_LightLocalCoverRetention_rows_of_kept
import Definitions.hex_ba.hex_6c.Def_WeightedCache3SUM_Alias_a64b3be7ea8b7b19
import Definitions.hex_af.hex_92.Def_WeightedCache3SUM_Alias_0a77a2090c5d3d77
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_2f.hex_6b.Def_WeightedCache3SUM_Alias_e2ad5e59f3af6ab7
import Definitions.hex_16.hex_cc.Def_WeightedCache3SUM_Alias_ed969675cd1be1e3
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Definitions.hex_4e.hex_be.Def_WeightedCache3SUM_Alias_d92129e9a4741fac
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_6b.hex_e5.Def_WeightedCache3SUM_Alias_9176929b72776235
import Theorems.hex_fa.hex_87.Thm_ThreeSum_LightPrimality_Procs_meets
import Definitions.hex_cb.hex_41.Def_WeightedCache3SUM_Alias_137b880911028d95
import Definitions.hex_84.hex_f6.Def_WeightedCache3SUM_Alias_a00dee90c4e0ea45
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Definitions.hex_5a.hex_92.Def_WeightedCache3SUM_Alias_4b4040d8de1fb856
import Definitions.hex_f1.hex_66.Def_WeightedCache3SUM_Alias_32e47c9a32bb047b
import Theorems.hex_0f.hex_33.Thm_ThreeSum_LightReportingAffine_meets
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Definitions.hex_10.hex_c6.Def_WeightedCache3SUM_Alias_276ab4baf5d9c1f3
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_bf.hex_8a.Thm_ThreeSum_LightSubsetEnumeration_output_length
import Theorems.hex_fe.hex_fa.Thm_ThreeSum_LightSubsetEnumeration_output_zero
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Definitions.hex_7d.hex_22.Def_WeightedCache3SUM_Alias_66dd70707634c020
import Definitions.hex_fc.hex_48.Def_WeightedCache3SUM_Alias_cdc5e7727f35fd80
import Definitions.hex_37.hex_2b.Def_WeightedCache3SUM_Alias_de9d37b5900d1a92
import Definitions.hex_e5.hex_7f.Def_WeightedCache3SUM_Alias_a495b72bdff1a7b5
import Definitions.hex_14.hex_0c.Def_WeightedCache3SUM_Alias_b5410f4bcc10d599
import Theorems.hex_1a.hex_09.Thm_ThreeSum_OneHotMask_extend_fin
import Theorems.hex_56.hex_8b.Thm_ThreeSum_OneHotMask_mem_natPositions
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_f9.hex_bc.Thm_ThreeSum_WeightedScore_corrections_zero
import Theorems.hex_a3.hex_5e.Thm_ThreeSum_WeightedScore_remaining_zero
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
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_length
attribute [local simp] ThreeSum.LightSubsetEnumeration.output_zero
attribute [local simp] ThreeSum.OneHotMask.extend_fin
attribute [local simp] ThreeSum.OneHotMask.mem_natPositions
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.WeightedScore.corrections_zero
attribute [local simp] ThreeSum.WeightedScore.remaining_zero
set_option autoImplicit false
open ThreeSum ThreeSum.LightCoverKeys
open Light GlobalEncoding GlobalKeyEnumeration LocalCoverBounds
open LightLocalCoverTables LightLocalCoverLayout LightLocalCoverSchedule
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightCoverKeys
namespace Procs
theorem _root_.solution {pMain h J free : ℕ} {μ : ℕ → ℤ} (S : Procs P pMain) (hw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 512 * h + J + 11 ≤ lim.depth) (hspace : space free h J ≤ lim.space) (hword : (word h J : ℤ) ≤ lim.word) :
    Meets lim P pMain d [h, J, free] μ (time h J)
      (fun r ν =>
        r = (keyHeader free h J : ℤ) ∧
          ν (keyHeader free h J) = ((LightGlobalKeys.localCount h ^ J : ℕ) : ℤ) ∧
            Seg ν (keyHeader free h J + 1) (globalKeys h J) ∧
              Seg ν free (LightLocalCoverInit.values free h) ∧
                Data ν h (maps (LightLocalCoverInit.base free) h) (hist0 (LightLocalCoverInit.base free) h)
                    (hist1 (LightLocalCoverInit.base free) h) (matrixPtr (LightLocalCoverInit.base free) h) ∧
                  ScheduleRows ν h (scheduleMaps (LightLocalCoverInit.base free) h) ∧
                    (∀ s : Occurrence h,
                        ν (candidates (LightLocalCoverInit.base free) h + s.val) = (candidateAt h s : ℤ)) ∧
                      (∀ i < outputCount (512 * h) h,
                          ν (afterCover free h + i) = (LocalMaskGraph.maskAt (512 * h) (2 * h) i : ℤ)) ∧
                        Kept μ ν free) :=
  by
  have hcspace : LightLocalCoverInit.space free h ≤ lim.space := (le_max_left _ _).trans hspace
  have hkspace : LightGlobalKeys.space (afterCover free h) h J ≤ lim.space := (le_max_right _ _).trans hspace
  have hcword : (LightLocalCoverInit.word h : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hkword : (LightGlobalKeys.word h J : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hbaseNext : free + 20 ≤ afterCover free h :=
    LightLocalCoverRetention.base_le_nextFree (LightLocalCoverInit.base free) h
  have hnextSpace : afterCover free h ≤ lim.space :=
    by
    have hs :
      LightLocalKeyRow.space (LightGlobalKeys.scratch (afterCover free h) h) (512 * h) (outputCount (512 * h) h) ≤
        lim.space :=
      (le_max_left _ _).trans hkspace
    unfold LightLocalKeyRow.space LightGlobalKeys.scratch at hs
    omega
  apply Meets.of_body S.main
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
        _root_.Light.Ends.callToThen ((S.cover.meets (d := d + 1) hw (by omega) hcspace hcword) _ (by omega)) ?_ ?_ ?_
          ?_
    | refine _root_.Light.Ends.callToThen (S.cover.meets (d := d + 1) hw (by omega) hcspace hcword) ?_ ?_ ?_ ?_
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
    on_goal -1 =>
      (rintro next μ₁ ⟨hnext, hheader, hdata, hrows, hindices, hkeep₁⟩;
        try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  have h0 : μ₁ free = (outputCount (512 * h) h : ℤ) := by
    simpa [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
      LightLocalCoverMetadata.values] using
      hheader 0
        (by
          simp [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
            LightLocalCoverMetadata.values])
  have h6 : μ₁ (free + 6) = (localPrime h : ℤ) := by
    simpa [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
      LightLocalCoverMetadata.values] using
      hheader 6
        (by
          simp [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
            LightLocalCoverMetadata.values])
  have h8 : μ₁ (free + 8) = (512 * h : ℤ) := by
    simpa [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
      LightLocalCoverMetadata.values] using
      hheader 8
        (by
          simp [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
            LightLocalCoverMetadata.values])
  have h9 : μ₁ (free + 9) = (2 * h : ℤ) := by
    simpa [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
      LightLocalCoverMetadata.values] using
      hheader 9
        (by
          simp [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
            LightLocalCoverMetadata.values])
  have h10 : μ₁ (free + 10) = (scheduleSize h : ℤ) := by
    simpa [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
      LightLocalCoverMetadata.values] using
      hheader 10
        (by
          simp [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
            LightLocalCoverMetadata.values])
  have h12 : μ₁ (free + 12) = (scheduleMaps (LightLocalCoverInit.base free) h : ℤ) := by
    simpa [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
      LightLocalCoverMetadata.values] using
      hheader 12
        (by
          simp [LightLocalCoverInit.values, LightLocalParameters.values, LightLocalCounts.values,
            LightLocalCoverMetadata.values])
  have hk :=
    S.keys.meets_with_masks (d := d + 1) (h := h) (J := J) (maps := scheduleMaps (LightLocalCoverInit.base free) h)
      (free := afterCover free h) hw (by omega) hkspace hkword le_rfl (fun j hj i hi => (hrows j hj i hi).1)
      (fun j hj i hi => (hrows j hj i hi).2)
  have haddress (i : ℕ) : ((free : ℤ) + (i : ℤ)).toNat = free + i := by omega
  have h6Read : μ₁ (((free : ℤ) + 6).toNat) = (localPrime h : ℤ) :=
    by
    rw [show ((free : ℤ) + 6).toNat = free + 6 by omega]
    exact h6
  have h8Read : μ₁ (((free : ℤ) + 8).toNat) = (512 * h : ℤ) :=
    by
    rw [show ((free : ℤ) + 8).toNat = free + 8 by omega]
    exact h8
  have h9Read : μ₁ (((free : ℤ) + 9).toNat) = (2 * h : ℤ) :=
    by
    rw [show ((free : ℤ) + 9).toNat = free + 9 by omega]
    exact h9
  have h10Read : μ₁ (((free : ℤ) + 10).toNat) = (scheduleSize h : ℤ) :=
    by
    rw [show ((free : ℤ) + 10).toNat = free + 10 by omega]
    exact h10
  have h12Read : μ₁ (((free : ℤ) + 12).toNat) = (scheduleMaps (LightLocalCoverInit.base free) h : ℤ) :=
    by
    rw [show ((free : ℤ) + 12).toNat = free + 12 by omega]
    exact h12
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
    | refine _root_.Light.Ends.callToThen (hk _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hk ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, h0, h6Read, h8Read, h9Read, h10Read,
            h12Read, hnext, afterCover]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [h0, h6Read, h8Read, h9Read, h10Read, h12Read, hnext, afterCover] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, h0, h6Read, h8Read, h9Read, h10Read, h12Read,
            hnext, afterCover] <;> omega)
    on_goal -1 =>
      (rintro result μ₂ ⟨hr, hcount, hkeys, hmasks, hkeep₂⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  refine
    ⟨hr, hcount, hkeys, LightLocalCoverRetention.header_of_kept hheader hkeep₂,
      LightLocalCoverRetention.data_of_kept hdata hkeep₂, LightLocalCoverRetention.rows_of_kept hrows hkeep₂,
      LightLocalCoverRetention.indices_of_kept hindices hkeep₂, hmasks, ?_⟩
  intro a ha
  exact (hkeep₂ a (by omega)).trans (hkeep₁ a ha)
end Procs
end ThreeSum.LightCoverKeys
