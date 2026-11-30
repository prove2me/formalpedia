-- Prove2me | solution 1 for Erdos274.ncard_eq_sum_set_fibers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:04.181962+00:00
-- url     : https://prove2.me/submissions/8e8e6e20-75de-437e-aa91-8dc3200a26a0

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped BigOperators
namespace Erdos274
theorem _root_.solution {α β : Type*} [Finite α] [Fintype β]
    (S : Set α) (f : α → β) :
    S.ncard = ∑ b : β, (S ∩ {a | f a = b}).ncard := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Set.ncard_eq_toFinset_card' S,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext a
  simp
end Erdos274
