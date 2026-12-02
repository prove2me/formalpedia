-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldDuplicateFoldPath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:28:16.986957+00:00
-- url     : https://prove2.me/submissions/07f57df0-8a64-40ac-a25e-0f7185cf90e5

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_72.hex_b0.Thm_MarshallHall_GeneralGrushko_unfoldSymmMonochromaticPath_read
import Theorems.hex_68.hex_88.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_comp
import Theorems.hex_41.hex_e5.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_map_of


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) (show V from allArrowTarget e₀) b)
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀)) :
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse L e₀
    (unfoldLabelling L e₀).symmPathRead
      (unfoldDuplicateFoldPath L e₀ q hq) =
      separatedMap (allArrowLabel L e₀) * L.symmPathRead q := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  let qlift := unfoldSymmMonochromaticPath L e₀
    (unfoldEdgeColor L e₀) q hq
  let eD : @Quiver.Hom (Symmetrify (UnfoldVertex (allArrowSource e₀)))
      (@Quiver.symmetrifyQuiver (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀))
      (unfoldNew (allArrowSource e₀))
      (unfoldVertexAt L (allArrowSource e₀) e₀ (allArrowTarget e₀)
        (unfoldEdgeColor L e₀)) :=
    Sum.inl (unfoldDuplicateForward L e₀)
  have hD : (unfoldLabelling L e₀).symmPathRead eD.toPath =
      separatedMap (allArrowLabel L e₀) := by
    erw [BinaryLabelling.symmPathRead_toPath]
    change separatedMap (unfoldEdgeLabel L e₀ (Sum.inr false)) = _
    rfl
  have hmap : (unfoldLabelling L e₀).symmPathRead
        ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀)).mapPath qlift) =
      (unfoldLabelling L e₀).pathRead qlift :=
    (unfoldLabelling L e₀).symmPathRead_map_of qlift
  change (unfoldLabelling L e₀).symmPathRead
      (eD.toPath.comp
        ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀)).mapPath qlift)) = _
  erw [BinaryLabelling.symmPathRead_comp]
  rw [hD]
  congr 1
  calc
    (unfoldLabelling L e₀).symmPathRead
        ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀)).mapPath qlift) =
      (unfoldLabelling L e₀).pathRead qlift := hmap
    _ = L.symmPathRead q :=
      unfoldSymmMonochromaticPath_read L e₀
        (unfoldEdgeColor L e₀) q hq
end MarshallHall.GeneralGrushko
