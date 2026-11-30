-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.Edge.lowerLevelTypes_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:36:59.596856+00:00
-- url     : https://prove2.me/submissions/5463951b-ab97-4d5f-b534-603dcaf6855e

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_f1.hex_df.Def_LeanPool_DeciSigma1_Holes_Fresh_ChannelPreservation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Definitions.hex_06.hex_4d.Def_LeanPool_DeciSigma1_Holes_Fresh_Bound
public import Theorems.hex_53.hex_17.Thm_DeciSigma1_Holes_Fresh_Edge_take_eq_top_append
public import Theorems.hex_87.hex_b2.Thm_DeciSigma1_Holes_Fresh_Edge_marker_fits
public import Theorems.hex_07.hex_b3.Thm_DeciSigma1_Holes_Fresh_Edge_edgePrefix_length
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_7f.hex_c2.Thm_DeciSigma1_Holes_Fresh_length_reversedBlocks
public import Theorems.hex_84.hex_0d.Thm_DeciSigma1_Holes_Fresh_length_upperSeq
public import Theorems.hex_8c.hex_b1.Thm_DeciSigma1_Holes_Fresh_marker_zero
public import Theorems.hex_bc.hex_ed.Thm_DeciSigma1_Holes_Fresh_mem_active_one
public import Theorems.hex_b7.hex_de.Thm_DeciSigma1_Holes_Fresh_mem_active_zero
public import Theorems.hex_40.hex_d8.Thm_DeciSigma1_Holes_Fresh_mem_markerTypes
public import Theorems.hex_20.hex_ee.Thm_DeciSigma1_Readers_Dominates_trans
public import Theorems.hex_25.hex_6e.Thm_DeciSigma1_Readers_FreshDominates_trans
public import Theorems.hex_57.hex_c5.Thm_DeciSigma1_Words_deletePositions_empty
public import Theorems.hex_3b.hex_35.Thm_DeciSigma1_Words_deletePositions_nil
public import Theorems.hex_b4.hex_6c.Thm_DeciSigma1_Words_greatestPreimage_empty
public import Theorems.hex_e5.hex_38.Thm_DeciSigma1_Words_retainedCount_empty
public import Theorems.hex_c1.hex_80.Thm_DeciSigma1_Words_retainedCount_greatestPreimage
public import Theorems.hex_a4.hex_0c.Thm_DeciSigma1_Words_retainedCount_zero
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Holes.Fresh.length_reversedBlocks
attribute [local simp] DeciSigma1.Holes.Fresh.length_upperSeq
attribute [local simp] DeciSigma1.Holes.Fresh.marker_zero
attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_one
attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_zero
attribute [local simp] DeciSigma1.Words.deletePositions_empty
attribute [local simp] DeciSigma1.Words.deletePositions_nil
attribute [local simp] DeciSigma1.Words.greatestPreimage_empty
attribute [local simp] DeciSigma1.Words.retainedCount_empty
attribute [local simp] DeciSigma1.Words.retainedCount_greatestPreimage
attribute [local simp] DeciSigma1.Words.retainedCount_zero
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α}
variable {S : Type} [Fintype S] [DecidableEq S] {T : Table α S k}
namespace DeciSigma1.Holes.Fresh
namespace Edge
theorem _root_.solution (hfr : ∀ i, T.Fresh W i)
    {t : ℕ} (e : Edge W t) {o : Fin k × ℕ × ℕ} (ho : o ∈ upperOccurrences W t)
    (hth : e.TraversedBy o) {p : ℕ} (hp0 : 0 < p)
    (hp : p + deletionMargin k (Fintype.card S) ≤ e.endDepth) :
    lowerLevelTypes W t (W o.1) (depthCut W t o p) =
      lowerLevelTypes W t (edgePrefix e p) (edgePrefix e p).length := by
  have hp' : p ≤ e.endDepth := by omega
  funext r
  apply Finset.ext
  intro τ
  simp only [lowerLevelTypes, mem_markerTypes, List.take_length]
  constructor
  · rintro ⟨m, hm, hs, rfl⟩
    have hfit := e.marker_fits hfr ho hth hp0 hp (by omega) (by omega : r.val + 1 ≤ t) hm hs
    rw [← e.edgePrefix_length ho hth hp'] at hfit
    rw [e.take_eq_top_append ho hth hp'] at hs
    exact ⟨m, hm, List.suffix_of_suffix_length_le hs (List.suffix_append _ _) hfit, rfl⟩
  · rintro ⟨m, hm, hs, rfl⟩
    refine ⟨m, hm, ?_, rfl⟩
    rw [e.take_eq_top_append ho hth hp']
    exact hs.trans (List.suffix_append _ _)
end Edge
end DeciSigma1.Holes.Fresh
