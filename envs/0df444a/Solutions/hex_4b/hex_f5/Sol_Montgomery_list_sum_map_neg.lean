-- Prove2me | solution 1 for Montgomery.list_sum_map_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:38:03.199524+00:00
-- url     : https://prove2.me/submissions/4be189f3-667e-4778-9896-a8265134a5a3

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map fun x => -f x).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring
end Montgomery
