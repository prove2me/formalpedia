-- Prove2me | solution 2 for LeanPool.K5MinorFreeChoosability.restrict_adj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:06.75876+00:00
-- url     : https://prove2.me/submissions/b3eaf212-789d-4b91-8802-3d591020826a

module
public import Definitions.hex_b8.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Basic
public import Mathlib
public import Definitions.hex_36.hex_21.Def_LeanPool_K5MinorFreeChoosability_Reach
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
variable {W : Type*}
theorem solution {G : SimpleGraph W} {s : Set W} {a b : W} :
    (restrict G s).Adj a b ↔ G.Adj a b ∧ a ∈ s ∧ b ∈ s := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold restrict; try unfold Adj; try unfold G.Adj; first | tauto | simp_all | grind | aesop)
