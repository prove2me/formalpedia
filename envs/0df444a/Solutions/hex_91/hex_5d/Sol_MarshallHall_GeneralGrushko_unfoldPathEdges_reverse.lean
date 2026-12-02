-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldPathEdges_reverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:36.125203+00:00
-- url     : https://prove2.me/submissions/61fdd0e1-8d30-44d5-bd3a-4494a20fd5e7

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_ea.hex_50.Thm_MarshallHall_GeneralGrushko_unfoldPathEdges_comp
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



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
    {x y : UnfoldVertex (allArrowSource e₀)}
    (p : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) x y) :
    unfoldPathEdges L e₀
        (@Quiver.Path.reverse (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀) (unfoldHasReverse L e₀).toHasReverse _ _ p) =
      (unfoldPathEdges L e₀ p).reverse.map unfoldEdgeReverse := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  induction p with
  | nil => rfl
  | cons p e ih =>
      change unfoldPathEdges L e₀
          ((Quiver.reverse e).toPath.comp p.reverse) =
        (unfoldPathEdges L e₀ p ++ [e.1]).reverse.map unfoldEdgeReverse
      rw [unfoldPathEdges_comp L e₀, ih]
      rw [List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil]
      change [unfoldEdgeReverse e.1] ++
          (unfoldPathEdges L e₀ p).reverse.map unfoldEdgeReverse =
        List.map unfoldEdgeReverse
          ([e.1] ++ (unfoldPathEdges L e₀ p).reverse)
      rfl
end MarshallHall.GeneralGrushko
