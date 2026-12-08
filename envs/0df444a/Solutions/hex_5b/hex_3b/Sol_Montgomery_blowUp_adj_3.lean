-- Prove2me | solution 3 for Montgomery.blowUp_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:29.330206+00:00
-- url     : https://prove2.me/submissions/74e75646-2cd1-4167-810e-346b6be848c0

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold blowUp; try unfold Adj; try unfold G.Adj; first | tauto | simp_all | grind | aesop)
