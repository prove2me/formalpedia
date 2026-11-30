-- Prove2me | solution 1 for ThreeSum.RawReporting.frontier_length_le_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:51:00.632202+00:00
-- url     : https://prove2.me/submissions/bac75df1-a98e-4efa-aa62-69fbfc74fc0d

import Definitions.hex_ec.hex_6c.Def_Submission_ThreeSum_RawIncidences
import Definitions.hex_20.hex_3b.Def_Submission_ThreeSum_Reporting
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Sort
import Definitions.hex_cb.hex_56.Def_Submission_ThreeSum_RawReporting
import Theorems.hex_77.hex_c1.Thm_ThreeSum_RawReporting_children_nodup
import Definitions.hex_57.hex_db.Def_WeightedCache3SUM_Alias_658daccd3d316101
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Definitions.hex_4b.hex_4c.Def_WeightedCache3SUM_Alias_8fbad9c88f62f530
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices



set_option autoImplicit false
open ThreeSum ThreeSum.RawReporting
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
namespace ThreeSum.RawReporting
theorem _root_.solution {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (hk : k ≤ J) : (frontier I w k).length ≤ (domain I w).card := by
  have h := Reporting.frontier_length_le_mass (domain I w) word (fun _ => 1)
    (children w.2.2) (prefixQuery I w) J k
    (fun r _ => partitionWord_length r.2.1) (word_children I w)
    (fun _ _ _ => rfl) (children_nodup w.2.2) hk
  simpa only [frontier, Finset.sum_const, smul_eq_mul, mul_one] using h
end ThreeSum.RawReporting
