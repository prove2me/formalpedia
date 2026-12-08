-- Prove2me | solution 3 for MarshallHall.GeneralGrushko.unfoldOriginalEdge_label
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:39:24.444904+00:00
-- url     : https://prove2.me/submissions/0325a134-7ebd-4db7-b0eb-8a02a262fe91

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
theorem solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    unfoldEdgeLabel L e₀ (Sum.inl (allArrowOf e)) = L.label e := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold unfoldEdgeLabel; try unfold Sum.inl; try unfold allArrowOf; first | rfl | ring | abel | norm_num | simp_all | grind)
