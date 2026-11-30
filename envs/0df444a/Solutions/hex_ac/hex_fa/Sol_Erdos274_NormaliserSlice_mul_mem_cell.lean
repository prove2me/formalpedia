-- Prove2me | solution 1 for Erdos274.NormaliserSlice.mul_mem_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:54.299099+00:00
-- url     : https://prove2.me/submissions/c71b729c-7278-4197-a227-9a8c2399c359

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
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable (C : Group.ExactCovering G ι)
namespace Erdos274.NormaliserSlice
theorem _root_.solution {i : ι} {x h : G} (hx : x ∈ C.reps i • (C.parts i : Set G))
    (hh : h ∈ C.parts i) : x * h ∈ C.reps i • (C.parts i : Set G) := by
  rw [mem_leftCoset_iff] at hx ⊢
  simpa [mul_assoc] using (C.parts i).mul_mem hx hh
end Erdos274.NormaliserSlice
