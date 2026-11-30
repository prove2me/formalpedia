-- Prove2me | solution 1 for Montgomery.card_P_blowUp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:49:53.125956+00:00
-- url     : https://prove2.me/submissions/f46de8bd-13d7-480c-bbc6-98d039784103

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Theorems.hex_46.hex_f7.Thm_Montgomery_Dense_card_univ


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution (i : Fin r) : #(P (Prod.snd : V × Fin r → Fin r) i) = Fintype.card V := by
  have : P (Prod.snd : V × Fin r → Fin r) i = (univ : Finset V) ×ˢ {i} := by
    ext ⟨x, j⟩
    simp [P, eq_comm]
  rw [this, card_product, card_singleton, mul_one, card_univ]
end Montgomery
