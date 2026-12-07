-- Prove2me | solution 2 for CliqueMinors.opG_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:28.882568+00:00
-- url     : https://prove2.me/submissions/724bbe06-43e1-4889-85b9-2cd31e42430c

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
theorem solution {G : SimpleGraph V} {x b a c u v : V} :
    (opG G x b a c).Adj u v ↔ u ≠ v ∧ u ≠ x ∧ u ≠ b ∧ v ≠ x ∧ v ≠ b ∧
      (G.Adj u v ∨ (u = a ∧ v = c) ∨ (u = c ∧ v = a)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
