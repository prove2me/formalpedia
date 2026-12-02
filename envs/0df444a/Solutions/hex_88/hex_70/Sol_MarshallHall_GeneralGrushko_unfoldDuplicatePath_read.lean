-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldDuplicatePath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:57.242279+00:00
-- url     : https://prove2.me/submissions/f0d5ae2a-0f5e-45bc-97ae-9c746f754b15

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_72.hex_b0.Thm_MarshallHall_GeneralGrushko_unfoldSymmMonochromaticPath_read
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
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) (show V from allArrowTarget e₀) b)
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀)) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _
      (unfoldDuplicatePath L e₀ q hq)) =
      separatedMap (allArrowLabel L e₀) * L.symmPathRead q := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  rw [unfoldDuplicatePath, BinaryLabelling.pathRead_comp,
    BinaryLabelling.pathRead_toPath]
  erw [unfoldSymmMonochromaticPath_read L e₀ (unfoldEdgeColor L e₀) q hq]
  simp [unfoldDuplicateForward, unfoldLabelling, unfoldEdgeLabel]
end MarshallHall.GeneralGrushko
