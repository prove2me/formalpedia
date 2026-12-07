-- Prove2me | solution 2 for FFactor.gadget_adj_inr_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:22.100547+00:00
-- url     : https://prove2.me/submissions/c52799fa-e0fd-4377-a8fc-242206db2d2f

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
    (gadget G f).Adj (.inr p) (.inl d) ↔ d.fst = p.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
