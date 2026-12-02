-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldDuplicateFoldPath_target_eq_old
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:57.815423+00:00
-- url     : https://prove2.me/submissions/bdb3168c-d675-4e65-8e81-a33eba41cf2b

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold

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
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _)
      (show V from allArrowTarget e₀)
      (show V from allArrowSource e₀))
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀)) :
    unfoldVertexAt L (allArrowSource e₀) e₀
        (show V from allArrowSource e₀) (unfoldEdgeColor L e₀) =
      unfoldOld (allArrowSource e₀) := by
  exact (unfoldVertexAt_eq_old_iff L (allArrowSource e₀) e₀
    (allArrowSource e₀) (unfoldEdgeColor L e₀)).mpr ⟨rfl, rfl⟩
end MarshallHall.GeneralGrushko
