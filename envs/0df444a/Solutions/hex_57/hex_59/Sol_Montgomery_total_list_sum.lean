-- Prove2me | solution 1 for Montgomery.total_list_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:23:39.949675+00:00
-- url     : https://prove2.me/submissions/f41b4f34-19fb-4a25-ac22-61be66ae1671

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Theorems.hex_f7.hex_4f.Thm_Montgomery_total_add


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {α : Type*} (L : List α) (f : α → Finset V → ℝ) :
    total r G (L.map f).sum = (L.map fun x => total r G (f x)).sum := by
  induction L with
  | nil => simp [total]
  | cons a L ih => simp [total_add, ih]
end Montgomery
