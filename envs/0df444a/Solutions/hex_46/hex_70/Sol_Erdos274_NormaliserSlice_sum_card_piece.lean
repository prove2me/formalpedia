-- Prove2me | solution 1 for Erdos274.NormaliserSlice.sum_card_piece
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:14.888064+00:00
-- url     : https://prove2.me/submissions/86f83089-020f-49b0-92e8-6964fe86a7d1

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Theorems.hex_b0.hex_7a.Thm_Erdos274_MassForm_card_cell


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
theorem _root_.solution [Fintype (G ⧸ N)] (i : ι) :
    ∑ δ : G ⧸ N, (piece C N i δ).card = Nat.card (C.parts i) := by
  classical
  let cellF := MassForm.cell C i
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := cellF) (t := (univ : Finset (G ⧸ N))) (f := fun x : G ↦ (x : G ⧸ N))
    (fun _ _ ↦ Finset.mem_univ _)
  have hcell : cellF.card = Nat.card (C.parts i) := MassForm.card_cell C i
  rw [← hcell, hfib]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 1
  ext x
  simp [cellF, piece, MassForm.cell]
end Erdos274.NormaliserSlice
