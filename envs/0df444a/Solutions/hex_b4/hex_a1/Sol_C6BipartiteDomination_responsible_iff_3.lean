-- Prove2me | solution 3 for C6BipartiteDomination.responsible_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:08.40263+00:00
-- url     : https://prove2.me/submissions/d5d128a6-ddcb-43c7-9f14-c3943cbd3b26

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic
import Definitions.hex_df.hex_80.Def_C6BipartiteDomination_Basic
set_option autoImplicit true
open C6BipartiteDomination
open Finset
variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V)
theorem solution
    (D X : Finset V) (v : V) :
    Responsible G D X v ↔ v ∉ D \ X ∧ ∀ u ∈ D \ X, ¬ G.Adj u v := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Responsible; try unfold G.Adj; first | tauto | simp_all | grind | aesop)
