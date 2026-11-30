-- Prove2me | solution 1 for Montgomery.list_sum_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:26:11.158427+00:00
-- url     : https://prove2.me/submissions/2845a544-100f-454f-86c6-78a60945127c

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {α β : Type*} (L : List α) (S : Finset β) (f : α → β → ℝ) :
    (L.map fun x => ∑ u ∈ S, f x u).sum = ∑ u ∈ S, (L.map fun x => f x u).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, sum_add_distrib]
end Montgomery
