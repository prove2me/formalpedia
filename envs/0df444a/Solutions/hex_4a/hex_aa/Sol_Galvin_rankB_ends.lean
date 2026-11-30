-- Prove2me | solution 1 for Galvin.rankB_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T01:38:14.524797+00:00
-- url     : https://prove2.me/submissions/8539c3ad-7ec0-40ff-abf1-4e6c9a852d48

module
public import Definitions.hex_09.hex_65.Def_GalvinLib_GaleShapley
public import Definitions.hex_c7.hex_e3.Def_GalvinLib_Kernel
public import Mathlib.Order.Interval.Finset.Fin
public import Definitions.hex_fc.hex_d8.Def_GalvinLib_Orientation
public import Theorems.hex_f6.hex_61.Thm_Galvin_choose_ends_eq

set_option autoImplicit true
@[expose] public section
public section
open Galvin
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
namespace Galvin
theorem _root_.solution (c : G.Coloring (Fin 2)) {Δ : ℕ} (φ : G.lineGraph.Coloring (Fin Δ))
    (idx : V → ℕ) (e : G.edgeSet) : rankB c φ idx (endB c e) (endA c e) = Δ - φ e := by
  have h : ∃ f : G.edgeSet, endA c f = endA c e ∧ endB c f = endB c e := ⟨e, rfl, rfl⟩
  rw [rankB]
  split_ifs
  rw [choose_ends_eq c e h]
end Galvin
