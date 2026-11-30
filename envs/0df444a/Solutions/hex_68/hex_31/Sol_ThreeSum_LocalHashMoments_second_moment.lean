-- Prove2me | solution 1 for ThreeSum.LocalHashMoments.second_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:37:12.884147+00:00
-- url     : https://prove2.me/submissions/c0263483-64ca-4c53-855c-21997482fbf7

import Definitions.hex_ed.hex_7e.Def_Submission_ThreeSum_HashFamily
import Definitions.hex_c2.hex_49.Def_Submission_ThreeSum_LocalGraph
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Definitions.hex_eb.hex_65.Def_Submission_ThreeSum_Greedy
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Definitions.hex_2d.hex_78.Def_Submission_ThreeSum_LocalHashMoments
import Theorems.hex_09.hex_2c.Thm_ThreeSum_LocalHashMoments_bad_partner_bound
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_aa.hex_fd.Thm_ThreeSum_HashFamily_trimmed_second_moment
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_cc.hex_4f.Thm_ThreeSum_LocalGraph_cross_separated
import Theorems.hex_29.hex_1a.Thm_ThreeSum_LocalGraph_edge_card
import Theorems.hex_27.hex_c4.Thm_ThreeSum_LocalGraph_endpoint_injective
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices



set_option autoImplicit false
open ThreeSum ThreeSum.LocalHashMoments
open Finset
open scoped BigOperators
open LocalGraph LocalCoverBounds
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {L h : ℕ}
namespace ThreeSum.LocalHashMoments
theorem _root_.solution (hsep : 2 * h < L)
    (hDelta : degree L h ≤ Fintype.card K)
    (hG : groupSize h ≤ Fintype.card K)
    (hE : outputCount L h * groupSize h ≤ Fintype.card K ^ 2)
    (target : K × K) (B : ℕ) :
    Fintype.card K ^ 2 * (∑ w, hitCount L h B w target ^ 2) ≤
      5 * Fintype.card (Edge L h) * Fintype.card (Weight L K) := by
  apply HashFamily.trimmed_second_moment left right endpoint_injective
    (cross_separated hsep) (2 * degree L h + groupSize h) bad_partner_bound
  · omega
  · simpa only [edge_card, outputCount, groupSize] using hE
end ThreeSum.LocalHashMoments
