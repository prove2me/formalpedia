-- Prove2me | solution 1 for Erdos274.NormaliserSlice.ncard_hits_le_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:42.326806+00:00
-- url     : https://prove2.me/submissions/01fa43eb-8f19-42df-a125-173f21160314

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (N : Subgroup G)
namespace Erdos274.NormaliserSlice
theorem _root_.solution (i : ι) :
    {δ : G ⧸ N | (piece C N i δ).Nonempty}.ncard ≤ N.index := by
  have : Finite (G ⧸ N) := by infer_instance
  calc {δ : G ⧸ N | (piece C N i δ).Nonempty}.ncard ≤ (Set.univ : Set (G ⧸ N)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = N.index := by rw [Set.ncard_univ]; rfl
end Erdos274.NormaliserSlice
