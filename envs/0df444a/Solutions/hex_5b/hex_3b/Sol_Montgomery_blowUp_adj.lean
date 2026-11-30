-- Prove2me | solution 1 for Montgomery.blowUp_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:49:29.43201+00:00
-- url     : https://prove2.me/submissions/93c02e38-5760-4fea-b8b6-7b83e20a32c0

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution {a b : V × Fin r} : (blowUp G r).Adj a b ↔ a.2 ≠ b.2 ∧ G.Adj a.1 b.1 :=
  Iff.rfl
end Montgomery
