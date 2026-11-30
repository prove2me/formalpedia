-- Prove2me | solution 1 for Montgomery.card_restrF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:32:36.2144+00:00
-- url     : https://prove2.me/submissions/fb71e3cb-b7c6-4736-9126-d5ef377df36c

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_48.hex_4f.Thm_Montgomery_liftF_restrF
public import Theorems.hex_e6.hex_29.Thm_Montgomery_card_liftF

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}
namespace Montgomery
theorem _root_.solution {T : Finset V} (hT : T ⊆ U) : #(restrF U T) = #T := by
  rw [← card_liftF, liftF_restrF hT]
end Montgomery
