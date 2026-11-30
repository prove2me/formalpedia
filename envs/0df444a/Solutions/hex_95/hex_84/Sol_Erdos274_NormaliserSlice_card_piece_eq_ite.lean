-- Prove2me | solution 1 for Erdos274.NormaliserSlice.card_piece_eq_ite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:50.252311+00:00
-- url     : https://prove2.me/submissions/589c19cf-0b05-405b-a20b-19c4e570141a

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Theorems.hex_c7.hex_17.Thm_Erdos274_NormaliserSlice_card_piece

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
theorem _root_.solution (i : ι) (δ : G ⧸ N) [Decidable (piece C N i δ).Nonempty] :
    (piece C N i δ).card =
      if (piece C N i δ).Nonempty then Nat.card (C.parts i ⊓ N : Subgroup G) else 0 := by
  split_ifs with h
  · exact card_piece C N h
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
end Erdos274.NormaliserSlice
