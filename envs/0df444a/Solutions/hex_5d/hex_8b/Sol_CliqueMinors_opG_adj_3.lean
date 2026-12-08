-- Prove2me | solution 3 for CliqueMinors.opG_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:05:09.608639+00:00
-- url     : https://prove2.me/submissions/eefed3a9-46e1-45a9-878c-4e0c634e3ae7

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold opG; try unfold Adj; try unfold G.Adj; first | tauto | simp_all | grind | aesop)
