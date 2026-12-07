-- Prove2me | solution 2 for CliqueMinors.contractG_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:36:51.458048+00:00
-- url     : https://prove2.me/submissions/ad0c8b37-d968-4683-b418-395f39ffaaaf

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
theorem solution {G : SimpleGraph V} {x y a b : V} :
    (contractG G x y).Adj a b ↔
      a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ (G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj y a)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
