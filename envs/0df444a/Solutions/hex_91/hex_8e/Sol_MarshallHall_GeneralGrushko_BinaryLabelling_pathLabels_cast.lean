-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.pathLabels_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:12.563845+00:00
-- url     : https://prove2.me/submissions/cc98d291-5cc4-49cd-8cf5-8f4ef79ce932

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
theorem _root_.solution {a b a' b' : V} (ha : a = a') (hb : b = b')
    (p : Path a b) :
    L.pathLabels (p.cast ha hb) = L.pathLabels p := by
  subst_vars
  rfl
end MarshallHall.GeneralGrushko.BinaryLabelling
