-- Prove2me | solution 3 for PretorsionImageClosed.mem_endNonunitsIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:02:08.109309+00:00
-- url     : https://prove2.me/submissions/988df0d8-d737-4ef6-9492-fe8b4b5d1985

module
public import Mathlib.RingTheory.Artinian.Ring
public import Definitions.hex_77.hex_8d.Def_PretorsionImageClosed_IndecomposableClosures_ModuleTraces
public import Definitions.hex_79.hex_2f.Def_PretorsionImageClosed_IndecomposableClosures_EndomorphismRadical
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Function
open PretorsionImageClosed
universe u v
variable {A : Type u} {X : Type v}
variable [Ring A] [AddCommGroup X] [Module A X]
theorem solution
    (hX : PretorsionImageClosed.IsIndecomposableModule A X)
    (hXlen : IsFiniteLength A X)
    (f : Module.End A X) :
    f ∈ endNonunitsIdeal hX hXlen ↔ ¬ IsUnit f := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold endNonunitsIdeal; try unfold IsUnit; first | tauto | simp_all | grind | aesop)
