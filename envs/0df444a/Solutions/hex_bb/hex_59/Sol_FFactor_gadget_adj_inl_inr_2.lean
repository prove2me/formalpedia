-- Prove2me | solution 2 for FFactor.gadget_adj_inl_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:21.978862+00:00
-- url     : https://prove2.me/submissions/074e1c35-fb9c-4c1c-9188-ec65c4e0ab12

module
public import Mathlib
public import Definitions.hex_e1.hex_1b.Def_FFactorLib_FFactorGadget
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph Classical
open FFactor
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℕ)
theorem solution {d : G.Dart} {p : Σ v : V, Fin (G.degree v - f v)} :
    (gadget G f).Adj (.inl d) (.inr p) ↔ d.fst = p.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
