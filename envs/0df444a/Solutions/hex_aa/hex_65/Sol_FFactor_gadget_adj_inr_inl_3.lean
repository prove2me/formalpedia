-- Prove2me | solution 3 for FFactor.gadget_adj_inr_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:31:18.785835+00:00
-- url     : https://prove2.me/submissions/2890f29a-83a2-4961-84bd-51cccc04d544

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold gadget; try unfold Adj; try unfold inr; first | tauto | simp_all | grind | aesop)
