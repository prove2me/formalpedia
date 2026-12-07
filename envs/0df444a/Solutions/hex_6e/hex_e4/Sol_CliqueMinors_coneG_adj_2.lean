-- Prove2me | solution 2 for CliqueMinors.coneG_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:53.574616+00:00
-- url     : https://prove2.me/submissions/9ea9c823-c9d4-44f2-a332-cb8141588e6f

module
public import Mathlib
public import Definitions.hex_41.hex_84.Def_CliqueMinorsLib_GraphOps
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open CliqueMinors
variable {V : Type*}
open scoped Classical
variable [Fintype V]
omit [Fintype V]
theorem solution {G : SimpleGraph V} {x a b : V} :
    (coneG G x).Adj a b ↔ G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
