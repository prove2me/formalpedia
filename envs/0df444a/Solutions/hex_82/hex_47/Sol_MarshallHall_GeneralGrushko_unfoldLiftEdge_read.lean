-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldLiftEdge_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:51.651329+00:00
-- url     : https://prove2.me/submissions/adb07fbf-d240-4990-b229-1a7dab85ca92

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_40.hex_42.Thm_MarshallHall_GeneralGrushko_unfoldOriginalEdgeAtColor_label
import Theorems.hex_b2.hex_74.Thm_MarshallHall_GeneralGrushko_unfoldPrePath_read
import Theorems.hex_ec.hex_dd.Thm_MarshallHall_GeneralGrushko_unfoldPostPath_read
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
      (unfoldLabelling L e₀) _ _ (unfoldLiftEdge L e₀ e)) =
      L.pathRead e.toPath := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  rw [unfoldLiftEdge, BinaryLabelling.pathRead_comp,
    BinaryLabelling.pathRead_comp, unfoldPrePath_read,
    BinaryLabelling.pathRead_toPath, unfoldPostPath_read]
  simpa [unfoldLabelling] using congrArg separatedMap
    (unfoldOriginalEdgeAtColor_label L e₀ e
      (unfoldEdgeColor L (allArrowOf e)) rfl)
end MarshallHall.GeneralGrushko
