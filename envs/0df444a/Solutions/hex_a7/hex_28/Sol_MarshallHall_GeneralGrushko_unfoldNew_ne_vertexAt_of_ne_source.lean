-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldNew_ne_vertexAt_of_ne_source
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:24:14.501288+00:00
-- url     : https://prove2.me/submissions/008721f3-b215-4083-a115-b4700c83e454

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
    (e₀ : AllArrow (V := V)) {b : Symmetrify V}
    (hb : (show V from b) ≠ allArrowSource e₀) :
    unfoldNew (allArrowSource e₀) ≠
      unfoldVertexAt L (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor L e₀) := by
  intro h
  have h' : unfoldVertexAt L (allArrowSource e₀) e₀
        (show V from b) (unfoldEdgeColor L e₀) =
      unfoldNew (allArrowSource e₀) := h.symm
  exact hb ((unfoldVertexAt_eq_new_iff L (allArrowSource e₀) e₀
    (show V from b) (unfoldEdgeColor L e₀)).mp h').1
end MarshallHall.GeneralGrushko
