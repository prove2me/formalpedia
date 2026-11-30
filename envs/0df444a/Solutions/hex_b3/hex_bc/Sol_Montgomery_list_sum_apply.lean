-- Prove2me | solution 1 for Montgomery.list_sum_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:25:19.135671+00:00
-- url     : https://prove2.me/submissions/5b9ba17a-606d-41a1-bc3b-90273ff29ca8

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
theorem _root_.solution {α : Type*} (L : List α) (f : α → Finset V → ℝ) (K : Finset V) :
    (L.map f).sum K = (L.map fun x => f x K).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]
end Montgomery
