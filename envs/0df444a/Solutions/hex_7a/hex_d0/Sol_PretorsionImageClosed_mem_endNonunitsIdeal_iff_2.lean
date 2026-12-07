-- Prove2me | solution 2 for PretorsionImageClosed.mem_endNonunitsIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:43:56.968487+00:00
-- url     : https://prove2.me/submissions/a2e3bdb2-960a-4956-92f5-9d20cc62f6b3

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
