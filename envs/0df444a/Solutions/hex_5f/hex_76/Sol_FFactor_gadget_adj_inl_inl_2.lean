-- Prove2me | solution 2 for FFactor.gadget_adj_inl_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:33:24.731396+00:00
-- url     : https://prove2.me/submissions/1023dce0-9280-44ce-8885-6c792cfe4b36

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
