-- Prove2me | solution 1 for BooleanIsoperimetry.mem_neighborhood_initSeg_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:28:39.630967+00:00
-- url     : https://prove2.me/submissions/b9d86b2a-6095-431c-b6fa-ddadbb8381d2

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_0c.hex_51.Def_LeanPool_BooleanIsoperimetry_Cube
public import Theorems.hex_a2.hex_f1.Thm_BooleanIsoperimetry_mem_neighborhood_iff
public import Theorems.hex_a8.hex_5d.Thm_BooleanIsoperimetry_rank_mono
public import Theorems.hex_a8.hex_48.Thm_BooleanIsoperimetry_hDist_gShift_le
public import Theorems.hex_90.hex_45.Thm_BooleanIsoperimetry_gShift_le_ball
attribute [local simp] BooleanIsoperimetry.mem_neighborhood_iff

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry
namespace BooleanIsoperimetry
theorem _root_.solution {n k : ℕ} {v : Cube n} :
    v ∈ neighborhood 1 (simplicialInitSeg n k) ↔ rank (gShift v) < k := by
  by_contra h_neq
  contrapose! h_neq; constructor <;> intro h <;> simp_all +decide only [mem_neighborhood_iff]
  · obtain ⟨ u, hu₁, hu₂ ⟩ := h
    exact lt_of_le_of_lt (rank_mono <| gShift_le_ball hu₂) (Finset.mem_filter.mp hu₁ |>.2)
  · exact ⟨ gShift v, by unfold simplicialInitSeg; aesop, hDist_gShift_le v ⟩
end BooleanIsoperimetry
