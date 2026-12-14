-- Prove2me | solution 2 for C6BipartiteDomination.mem_degreeTo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:37.711013+00:00
-- url     : https://prove2.me/submissions/294dae50-6b54-4979-9f61-ad48146bd753

import Mathlib
import Definitions.hex_c8.hex_eb.Def_C6BipartiteDomination_A5
import Definitions.hex_0f.hex_3a.Def_C6BipartiteDomination_A6
set_option autoImplicit true
open C6BipartiteDomination
open Finset BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)
open Classical
theorem solution (A : Finset V) (v u : V) :
    u ∈ A.filter (fun x => G.Adj v x) ↔ u ∈ A ∧ G.Adj v u := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold A.filter; try unfold G.Adj; first | tauto | simp_all | grind | aesop)
