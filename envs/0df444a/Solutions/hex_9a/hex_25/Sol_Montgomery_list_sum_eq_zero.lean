-- Prove2me | solution 1 for Montgomery.list_sum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:26:14.718394+00:00
-- url     : https://prove2.me/submissions/5992277c-9323-4262-910e-e679939d9079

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
theorem _root_.solution {α : Type*} {L : List α} {f : α → ℝ} (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  rw [List.map_congr_left h]
  simp
end Montgomery
