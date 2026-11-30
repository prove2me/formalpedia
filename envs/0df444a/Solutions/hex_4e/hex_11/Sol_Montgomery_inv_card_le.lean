-- Prove2me | solution 1 for Montgomery.inv_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:37:27.16077+00:00
-- url     : https://prove2.me/submissions/74e02aa7-0de6-4dc9-a060-640dcb34af64

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {ℋ : Finset (Finset V)} {a : ℝ} (ha : 0 < a) (h : a ≤ #ℋ) :
    (#ℋ : ℝ)⁻¹ ≤ 1 / a := by
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le ha h
end Montgomery
