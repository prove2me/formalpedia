-- Prove2me | solution 3 for FFactor.gadget_adj_inl_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:02:56.945025+00:00
-- url     : https://prove2.me/submissions/d58d0c5e-9809-4269-9d3d-471455cda789

module
public import Mathlib
public import Definitions.hex_e1.hex_1b.Def_FFactorLib_FFactorGadget
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph Classical
open FFactor
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℕ)
theorem solution {d d' : G.Dart} :
    (gadget G f).Adj (.inl d) (.inl d') ↔ d' = d.symm := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold gadget; try unfold Adj; try unfold inl; first | tauto | simp_all | grind | aesop)
