-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.pathLabels_eq_of_endpoint_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:23:04.073341+00:00
-- url     : https://prove2.me/submissions/b71c467b-fad9-47e9-971e-2ed2cb78e5ca

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))
namespace MarshallHall.GeneralGrushko.BinaryLabelling
theorem _root_.solution {a b c : V} (h : b = c)
    (p : Path a b) :
    L.pathLabels (h ▸ p) = L.pathLabels p := by
  cases h
  rfl
end MarshallHall.GeneralGrushko.BinaryLabelling
