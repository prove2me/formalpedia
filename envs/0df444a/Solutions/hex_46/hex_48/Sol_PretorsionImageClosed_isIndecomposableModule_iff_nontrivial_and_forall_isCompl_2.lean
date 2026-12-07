-- Prove2me | solution 2 for PretorsionImageClosed.isIndecomposableModule_iff_nontrivial_and_forall_isCompl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:07.818869+00:00
-- url     : https://prove2.me/submissions/b406dbda-613d-4c84-8e66-39250edaf529

module
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Definitions.hex_10.hex_f9.Def_PretorsionImageClosed_Modules_LocalRingIdempotents
public import Definitions.hex_7f.hex_b2.Def_PretorsionImageClosed_Modules_IndecomposableModule
set_option autoImplicit true
@[expose] public section
public section
open PretorsionImageClosed
universe u v w
variable (A : Type u) (M : Type v) [Semiring A] [AddCommMonoid M] [Module A M]
variable {A M}
theorem solution :
    IsIndecomposableModule A M ↔
      Nontrivial M ∧ ∀ N P : Submodule A M, IsCompl N P → N = ⊥ ∨ P = ⊥ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
