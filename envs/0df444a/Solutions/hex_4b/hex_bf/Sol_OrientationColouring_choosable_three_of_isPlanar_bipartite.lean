-- Prove2me | solution 1 for OrientationColouring.choosable_three_of_isPlanar_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:59:14.946274+00:00
-- url     : https://prove2.me/submissions/aae12b12-9713-4d91-be06-47c971486fb7

module
public import Mathlib
public import Definitions.hex_0c.hex_4a.Def_AlonTarsiLib_AlonTarsi
public import Definitions.hex_02.hex_7a.Def_AlonTarsiChoosability_Solution
public import Theorems.hex_43.hex_11.Thm_AlonTarsi_choosable_three_of_isPlanar_bipartite


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open OrientationColouring
open AlonTarsi
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V]
namespace OrientationColouring
theorem _root_.solution [Finite V] {Color : Type*} (G : SimpleGraph V)
    (hP : LeanPool.K5MinorFreeChoosability.IsPlanar G) (hB : G.Colorable 2)
    (L : V → Finset Color) (hL : ∀ v, 3 ≤ (L v).card) :
    ∃ f : V → Color, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v :=
  AlonTarsi.choosable_three_of_isPlanar_bipartite G hP hB L hL
end OrientationColouring
