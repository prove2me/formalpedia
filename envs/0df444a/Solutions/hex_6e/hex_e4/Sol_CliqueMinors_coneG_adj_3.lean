-- Prove2me | solution 3 for CliqueMinors.coneG_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:05:42.629749+00:00
-- url     : https://prove2.me/submissions/27fbc6af-6bac-4ba9-820a-bf1aa9184a3d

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold coneG; try unfold Adj; try unfold G.Adj; first | tauto | simp_all | grind | aesop)
