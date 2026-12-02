-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldMonochromaticPath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:05.354704+00:00
-- url     : https://prove2.me/submissions/374d7da6-25ed-45d8-93a1-345ee01fb8be

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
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
    (e₀ : AllArrow (V := V)) (color : Bool)
    {x y : V} (p : @Quiver.Path V _ x y)
    (hp : L.IsMonochromatic p color) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀)
      _ _ (unfoldMonochromaticPath L e₀ color p hp)) =
      L.pathRead p := by
  letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
  letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
    unfoldHasReverse L e₀
  induction p with
  | nil =>
      simp [unfoldMonochromaticPath, BinaryLabelling.pathRead,
        BinaryLabelling.pathLabels, factorWordProd]
  | cons p e ih =>
      have htail : L.IsMonochromatic p color := by
        intro z hz
        exact hp z (by
          simp only [BinaryLabelling.pathLabels, List.mem_append]
          exact Or.inl hz)
      have hecolor : binarySumIndex (G := G) (H := H) (L.label e) = color := by
        exact hp (L.label e) (by
          simp only [BinaryLabelling.pathLabels, List.mem_append,
            List.mem_singleton]
          exact Or.inr trivial)
      simp only [unfoldMonochromaticPath]
      rw [← Path.comp_toPath_eq_cons, ← Path.comp_toPath_eq_cons,
        BinaryLabelling.pathRead_comp, ih htail,
        BinaryLabelling.pathRead_toPath]
      change L.pathRead p * separatedMap (L.label e) = L.pathRead (p.cons e)
      rw [← Path.comp_toPath_eq_cons, L.pathRead_comp,
        L.pathRead_toPath]
end MarshallHall.GeneralGrushko
