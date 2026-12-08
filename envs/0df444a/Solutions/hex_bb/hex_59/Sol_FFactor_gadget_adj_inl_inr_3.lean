-- Prove2me | solution 3 for FFactor.gadget_adj_inl_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:31:18.939902+00:00
-- url     : https://prove2.me/submissions/6bf4fc84-19dc-4d12-9500-63ab4dbaaf01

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
