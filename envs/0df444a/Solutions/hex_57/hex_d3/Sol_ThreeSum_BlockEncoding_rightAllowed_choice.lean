-- Prove2me | solution 1 for ThreeSum.BlockEncoding.rightAllowed_choice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:57:48.755296+00:00
-- url     : https://prove2.me/submissions/90f1d028-a925-4389-9766-eb60b5f5e9aa

import Definitions.hex_d9.hex_c1.Def_Submission_ThreeSum_BlockRows
import Definitions.hex_48.hex_1b.Def_Submission_ThreeSum_RawPrefixCounts
import Definitions.hex_6f.hex_41.Def_Submission_ThreeSum_BlockEncoding
import Theorems.hex_63.hex_12.Thm_ThreeSum_BlockEncoding_row_leftSubset
import Theorems.hex_d8.hex_f6.Thm_ThreeSum_BlockEncoding_row_rightSubset
import Theorems.hex_86.hex_7b.Thm_ThreeSum_BlockEncoding_row_outputSubset
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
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
import Theorems.hex_dd.hex_28.Thm_ThreeSum_GlobalEncoding_retained_survives
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_5b.hex_8d.Thm_ThreeSum_LocalGraph_edge_data
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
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
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices


attribute [local simp] ThreeSum.BlockEncoding.row_leftSubset
attribute [local simp] ThreeSum.BlockEncoding.row_rightSubset
attribute [local simp] ThreeSum.BlockEncoding.row_outputSubset

set_option autoImplicit false
open ThreeSum ThreeSum.BlockEncoding
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences BlockRows
namespace ThreeSum.BlockEncoding
theorem _root_.solution {h J : ℕ} (t : ChoiceTuple h J) (q : GlobalOutput h J)
    (hq : tupleOutput t = q) : RightAllowed (outputOccurrences q) (rightSubset t) := by
  intro i
  have ho : occurrence (t i) = outputOccurrences q i := congrArg (fun q => (q i).1) hq
  refine ⟨by simpa only [row_rightSubset] using (edge_data (edge (t i))).2.1, ?_⟩
  have hs := (retained_survives (t i)).2
  simpa only [row_rightSubset, right, ho] using hs
end ThreeSum.BlockEncoding
