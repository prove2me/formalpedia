-- Prove2me | solution 1 for Montgomery.card_nbrIn_blowUp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:10:23.450568+00:00
-- url     : https://prove2.me/submissions/f91dea23-373f-48b8-82d9-9eb877db2063

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Theorems.hex_f1.hex_e9.Thm_Montgomery_nbrIn_blowUp

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution {x : V} {i j : Fin r} (hj : j ≠ i) :
    #(nbrIn (blowUp G r) Prod.snd (x, i) j) = G.degree x := by
  rw [nbrIn_blowUp hj, card_product, card_singleton, mul_one,
    SimpleGraph.card_neighborFinset_eq_degree]
end Montgomery
