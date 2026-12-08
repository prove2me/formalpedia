-- Prove2me | solution 3 for CliqueMinors.contractG_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:20:11.818052+00:00
-- url     : https://prove2.me/submissions/94993f7c-2725-49e1-be90-29dd7ebaa7f3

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold contractG; try unfold Adj; try unfold G.Adj; first | rfl | ring | abel | norm_num | simp_all | grind)
