-- Prove2me | solution 3 for SixFlow.MG.ind_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:33:53.474489+00:00
-- url     : https://prove2.me/submissions/3f0b1d8e-ae1b-485b-8cf0-7f3886feb24b

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
theorem solution (F : Finset E) (a : A) (e : E) : ind F a e = if e ∈ F then a else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold ind; first | rfl | simp_all | ring | omega | grind | aesop)
