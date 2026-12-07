-- Prove2me | solution 2 for Montgomery.blowUp_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:27.560661+00:00
-- url     : https://prove2.me/submissions/ca4e819e-b644-45a0-99cc-f0b0823fdc76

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
theorem solution {a b : V × Fin r} : (blowUp G r).Adj a b ↔ a.2 ≠ b.2 ∧ G.Adj a.1 b.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
