-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldReverseFree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:26:58.680136+00:00
-- url     : https://prove2.me/submissions/8b67c5da-b2d5-41c9-9eeb-e348036d7e5f

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Theorems.hex_23.hex_6c.Thm_MarshallHall_GeneralGrushko_fold_allArrow_reverse_ne


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {a b : V} (e₀ : AllArrow (V := V))
    (hfree : ReverseFree (V := V)) :
    letI : Fintype (foldVertex a b) := foldVertexFintype a b
    letI : Quiver (foldVertex a b) := foldQuiver e₀
    letI : HasInvolutiveReverse (foldVertex a b) := foldHasReverse e₀
    letI (x y : foldVertex a b) : Fintype (x ⟶ y) :=
      foldQuiverHomFintype e₀ x y
    ReverseFree (V := foldVertex a b) := by
  letI : Fintype (foldVertex a b) := foldVertexFintype a b
  letI : Quiver (foldVertex a b) := foldQuiver e₀
  letI : HasInvolutiveReverse (foldVertex a b) := foldHasReverse e₀
  letI (x y : foldVertex a b) : Fintype (x ⟶ y) :=
    foldQuiverHomFintype e₀ x y
  exact fold_allArrow_reverse_ne e₀ hfree
end MarshallHall.GeneralGrushko
