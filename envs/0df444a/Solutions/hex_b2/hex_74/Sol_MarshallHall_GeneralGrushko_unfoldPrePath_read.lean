-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldPrePath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:11.906979+00:00
-- url     : https://prove2.me/submissions/588ca952-a812-4965-8335-351d3ebf20f0

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_f5.hex_c4.Thm_MarshallHall_GeneralGrushko_unfoldSwitchOldNew_read
import Theorems.hex_ea.hex_f3.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_pathRead_cast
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
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _ (unfoldPrePath L e₀ e)) = 1 := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  by_cases hx : x ≠ allArrowSource e₀
  · simp [unfoldPrePath, hx, unfoldCanonical_eq_vertexAt_of_ne,
      BinaryLabelling.pathRead_cast]
  · have hx' : x = allArrowSource e₀ := by
      exact Classical.byContradiction hx
    subst x
    by_cases hcolor : unfoldEdgeColor L (allArrowOf e) =
        unfoldEdgeColor L e₀
    · simp [unfoldPrePath, hx, hcolor, unfoldCanonical_eq_old,
        BinaryLabelling.pathRead_cast]
    · simp [unfoldPrePath, hx, hcolor, unfoldCanonical_eq_old,
        BinaryLabelling.pathRead_cast, unfoldSwitchOldNew_read]
end MarshallHall.GeneralGrushko
