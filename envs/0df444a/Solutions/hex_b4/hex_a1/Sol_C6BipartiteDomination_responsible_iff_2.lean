-- Prove2me | solution 2 for C6BipartiteDomination.responsible_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:03.0926+00:00
-- url     : https://prove2.me/submissions/dda21286-d2cd-4d79-bdd3-af1cfc8e85e9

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
  first | exact Iff.rfl | rfl | simp
