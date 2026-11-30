-- Prove2me | solution 1 for Erdos274.MassForm.card_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:23.334129+00:00
-- url     : https://prove2.me/submissions/80a1aeea-754e-4e5e-a5ab-4d1223ef49eb

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.MassForm
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι)
namespace Erdos274.MassForm
theorem _root_.solution (i : ι) : (cell C i).card = Nat.card (C.parts i) := by
  classical
  unfold cell
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change Nat.card ↑(C.reps i • (C.parts i : Set G)) = _
  rw [Set.natCard_smul_set]
  rfl
end Erdos274.MassForm
