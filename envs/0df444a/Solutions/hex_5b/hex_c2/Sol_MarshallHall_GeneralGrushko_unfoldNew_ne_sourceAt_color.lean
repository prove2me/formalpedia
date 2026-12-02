-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldNew_ne_sourceAt_color
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:32:01.361817+00:00
-- url     : https://prove2.me/submissions/31f53659-71c1-4f10-845c-2f267f64bf6f

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_b4.hex_49.Thm_MarshallHall_GeneralGrushko_unfoldNew_ne_old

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
    (e₀ : AllArrow (V := V)) :
    unfoldNew (allArrowSource e₀) ≠
      unfoldVertexAt L (allArrowSource e₀) e₀
        (allArrowSource e₀) (unfoldEdgeColor L e₀) := by
  intro h
  have hold :
      unfoldVertexAt L (allArrowSource e₀) e₀
          (allArrowSource e₀) (unfoldEdgeColor L e₀) =
        unfoldOld (allArrowSource e₀) :=
    (unfoldVertexAt_eq_old_iff L (allArrowSource e₀) e₀
      (allArrowSource e₀) (unfoldEdgeColor L e₀)).mpr ⟨rfl, rfl⟩
  exact unfoldNew_ne_old (allArrowSource e₀) (h.trans hold)
end MarshallHall.GeneralGrushko
