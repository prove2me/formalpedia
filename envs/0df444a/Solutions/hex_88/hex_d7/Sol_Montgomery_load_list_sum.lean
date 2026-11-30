-- Prove2me | solution 1 for Montgomery.load_list_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:23:19.909525+00:00
-- url     : https://prove2.me/submissions/167c2b31-704f-40f0-bbb2-b47936ca2786

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Theorems.hex_1b.hex_a6.Thm_Montgomery_load_add


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {α : Type*} (L : List α) (f : α → Finset V → ℝ) (p q : V) :
    load r G (L.map f).sum p q = (L.map fun x => load r G (f x) p q).sum := by
  induction L with
  | nil => simp [load]
  | cons a L ih => simp [load_add, ih]
end Montgomery
