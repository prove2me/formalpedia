-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.symmPathLabels_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:15:21.766137+00:00
-- url     : https://prove2.me/submissions/de899ff0-d7f4-43e6-9332-4891623e92a9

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
theorem _root_.solution {a b a' b' : Symmetrify V}
    (ha : a = a') (hb : b = b')
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a b) :
    L.symmPathLabels (p.cast ha hb) = L.symmPathLabels p := by
  subst_vars
  rfl
end MarshallHall.GeneralGrushko.BinaryLabelling
